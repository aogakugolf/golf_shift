import { initializeApp } from 'https://www.gstatic.com/firebasejs/10.12.2/firebase-app.js';
import { getAuth, signInWithEmailAndPassword, createUserWithEmailAndPassword, deleteUser, sendPasswordResetEmail, signOut, onAuthStateChanged } from 'https://www.gstatic.com/firebasejs/10.12.2/firebase-auth.js';
import { getFirestore, collection, doc, getDoc, getDocs, setDoc, updateDoc, onSnapshot, writeBatch, query, where, limit, orderBy, arrayUnion, arrayRemove, increment } from 'https://www.gstatic.com/firebasejs/10.12.2/firebase-firestore.js';
import { firebaseConfig, LOGIN_EMAIL_DOMAIN } from './firebase-config.js';

const app = initializeApp(firebaseConfig);
const auth = getAuth(app);
const db = getFirestore(app);

/* ============ 設定 ============ */

const MIN_STAFF = 6;
const MAX_STAFF = 14;
const DEFAULT_MAX_RESCHEDULE = 5; // 未設定時の曜日ごとの振替上限
let maxReschedulePerDay = DEFAULT_MAX_RESCHEDULE; // 今期の上限（config/settings で幹部・管理者が設定）
const MY_SHIFT_PER_DAY = 3; // マイシフトに表示する各曜日の件数
const WEEKDAYS = ['日', '月', '火', '水', '木', '金', '土'];
const OPEN_DAYS = ['月', '火', '水', '木', '金', '土'];

const defaultMaster = {
  '月': ['スタッフA', 'スタッフB', 'スタッフC', 'スタッフD', 'スタッフE', 'スタッフF'],
  '火': ['スタッフA', 'スタッフB', 'スタッフC', 'スタッフD', 'スタッフE', 'スタッフF'],
  '水': ['スタッフA', 'スタッフB', 'スタッフC', 'スタッフD', 'スタッフE', 'スタッフF'],
  '木': ['スタッフA', 'スタッフB', 'スタッフC', 'スタッフD', 'スタッフE', 'スタッフF'],
  '金': ['スタッフA', 'スタッフB', 'スタッフC', 'スタッフD', 'スタッフE', 'スタッフF'],
  '土': ['スタッフA', 'スタッフB', 'スタッフC', 'スタッフD', 'スタッフE', 'スタッフF']
};

/* ============ ユーティリティ ============ */
// XSS対策：HTMLに埋め込む文字列は必ずこれを通す
function esc(s) {
  return String(s).replace(/[&<>"']/g, c => (
    { '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[c]
  ));
}

// 表記ゆれ対策：全角/半角・前後空白・連続空白を統一
function normName(s) {
  return String(s || '').normalize('NFKC').replace(/\s+/g, ' ').trim();
}

function loadJSON(key, fallback) {
  try {
    const v = JSON.parse(localStorage.getItem(key));
    return v === null || v === undefined ? fallback : v;
  } catch (e) {
    console.error('Load error:', key, e);
    return fallback;
  }
}

function clone(o) { return JSON.parse(JSON.stringify(o)); }

function sanitizeMaster(m) {
  const out = {};
  OPEN_DAYS.forEach(d => {
    const list = Array.isArray(m && m[d]) ? m[d] : [];
    out[d] = [...new Set(list.map(normName).filter(Boolean))];
  });
  return out;
}

/* ============ 状態 ============ */
const TAB_VIEWS = { home: 'dashboard-view', calendar: 'calendar-view', history: 'history-view', menu: 'menu-view' };
const APP_TITLES = { shift: 'オークラ振替連絡', practice: '練習ノート' };
let appMode = null; // 'switcher'（機能切り替え画面）/ 'shift'（振替連絡）/ 'practice'（練習ノート）
let currentTab = 'home'; // 下部タブで表示中の画面
let closedDays = {}; // 練習なし（休業）の日 'YYYY-MM-DD' -> 理由（config/closed）
let masterConfig = clone(defaultMaster);
let userDayRescheduleCounts = {};
let pendingRequests = [];
let currentUserRole = null;

// シフトは「固定メンバーとの差分」だけを保存する（Firestore: shifts/{日付}）
// overrides[日付] = { removed: [固定メンバー名...], added: [{name, originDate, type}...] }
let overrides = {};

// 未保存の変更（saveStorage でまとめて Firestore に書き込む）
const dirty = { dates: new Set(), days: new Set(), reqs: new Set(), master: false };

function migrateLegacy(legacy) {
  const out = {};
  Object.entries(legacy || {}).forEach(([date, list]) => {
    if (!Array.isArray(list)) return;
    const fixedNames = masterConfig[getDayName(date)] || [];
    const kept = list.filter(m => m.type === 'fixed').map(m => normName(m.name));
    out[date] = {
      removed: fixedNames.filter(n => !kept.includes(n)),
      added: list
        .filter(m => m.type !== 'fixed' || !fixedNames.includes(normName(m.name)))
        .map(m => ({ name: normName(m.name), originDate: m.originDate, type: m.type }))
    };
  });
  return out;
}

let currentMonday = getMonday(new Date());
let selectedDateStr = formatDate(currentMonday);

/* ============ 日付ヘルパー ============ */
function getMonday(d) {
  const date = new Date(d);
  date.setHours(0, 0, 0, 0);
  const day = date.getDay();
  date.setDate(date.getDate() - day + (day === 0 ? -6 : 1));
  return date;
}

function formatDate(d) {
  const y = d.getFullYear();
  const m = String(d.getMonth() + 1).padStart(2, '0');
  const dd = String(d.getDate()).padStart(2, '0');
  return `${y}-${m}-${dd}`;
}

function getDayName(dateStr) {
  if (!dateStr || typeof dateStr !== 'string') return '';
  const d = new Date(dateStr.replace(/-/g, '/'));
  if (isNaN(d.getTime())) return '';
  return WEEKDAYS[d.getDay()] || '';
}

function getWeekDays(monday) {
  return Array.from({ length: 6 }, (_, i) => {
    const d = new Date(monday);
    d.setDate(monday.getDate() + i);
    return d;
  });
}

/* ============ シフト操作（差分ベース） ============ */
function getOv(date) {
  dirty.dates.add(date);
  if (!overrides[date]) overrides[date] = { removed: [], added: [] };
  return overrides[date];
}

function getFixedNames(date) {
  return masterConfig[getDayName(date)] || [];
}

// 常に新しい配列を返す（保存データを直接いじらない）
function getShiftObjectsForDate(date) {
  const o = overrides[date] || { removed: [], added: [] };
  const fixed = getFixedNames(date)
    .filter(n => !o.removed.includes(n))
    .map(name => ({ name, originDate: date, type: 'fixed' }));
  return fixed.concat(o.added.map(a => ({ ...a })));
}

function hasMember(date, name) {
  return getShiftObjectsForDate(date).some(m => m.name === name);
}

function removeMember(date, item) {
  dirty.dates.add(date);
  const o = getOv(date);
  if (item.type === 'fixed' && getFixedNames(date).includes(item.name)) {
    if (!o.removed.includes(item.name)) o.removed.push(item.name);
  } else {
    const i = o.added.findIndex(a =>
      a.name === item.name && (a.type === item.type || !item.type) && (!item.originDate || a.originDate === item.originDate));
    if (i >= 0) {
      o.added.splice(i, 1);
    } else {
      const idxByName = o.added.findIndex(a => a.name === item.name);
      if (idxByName >= 0) o.added.splice(idxByName, 1);
    }
  }
}

function addMember(date, item) {
  dirty.dates.add(date);
  const o = getOv(date);
  if (item.type === 'fixed' && getFixedNames(date).includes(item.name)) {
    o.removed = o.removed.filter(n => n !== item.name);
  } else {
    o.added.push({ name: item.name, originDate: item.originDate, type: item.type });
  }
}

/* ============ 振替回数 ============ */
function getRescheduleUsed(name, dayName) {
  return userDayRescheduleCounts[`${dayName}_${name}`] || 0;
}

function updateRescheduleCount(name, dayName, delta) {
  const key = `${dayName}_${name}`;
  dirty.days.add(dayName);
  userDayRescheduleCounts[key] = Math.max(0, (userDayRescheduleCounts[key] || 0) + delta);
}

/* ============ 保存 ============ */
async function saveStorage() {
  try {
    const batch = writeBatch(db);
    dirty.dates.forEach(d => batch.set(doc(db, 'shifts', d), overrides[d] || { removed: [], added: [] }));
    dirty.days.forEach(day => {
      const c = {};
      Object.entries(userDayRescheduleCounts).forEach(([k, v]) => {
        if (k.startsWith(day + '_')) c[k.slice(day.length + 1)] = v;
      });
      batch.set(doc(db, 'counts', day), { c });
    });
    dirty.reqs.forEach(id => {
      batch.delete(doc(db, 'requests', String(id)));
      batch.delete(doc(db, 'requestPhotos', String(id))); // 添付写真も一緒に削除（無ければ何もしない）
    });
    if (dirty.master) batch.set(doc(db, 'config', 'master'), masterConfig);
    dirty.dates.clear(); dirty.days.clear(); dirty.reqs.clear(); dirty.master = false;
    await batch.commit();
  } catch (e) {
    console.error(e);
    alert('保存に失敗しました。通信状況や権限を確認し、画面を再読み込みしてください。');
  }
  render();
}

/* ============ 確認ダイアログ（ブラウザ標準のconfirmは一瞬で閉じる端末があるため自前で表示） ============ */
function askConfirm(message) {
  return new Promise(resolve => {
    const wrap = document.createElement('div');
    wrap.className = 'modal';
    wrap.style.display = 'flex';
    wrap.style.zIndex = '10000';
    wrap.innerHTML = `
      <div class="modal-content">
        <div class="modal-title" style="white-space:pre-wrap;">${esc(message)}</div>
        <div class="modal-actions">
          <button class="btn-action" data-ans="no">いいえ</button>
          <button class="btn-main" style="padding: 8px 16px; flex: initial;" data-ans="yes">はい</button>
        </div>
      </div>`;
    wrap.addEventListener('click', e => {
      const b = e.target.closest('button[data-ans]');
      if (!b) return;
      wrap.remove();
      resolve(b.dataset.ans === 'yes');
    });
    document.body.appendChild(wrap);
  });
}

/* ============ 認証・メニュー ============ */
function isStaffRole() {
  return currentUserRole === 'admin' || currentUserRole === 'executive';
}

function requireStaff() {
  if (!isStaffRole()) {
    alert('管理者または幹部のみ実行できます。');
    return false;
  }
  return true;
}

function toggleDropdownMenu(e) {
  e.stopPropagation();
  document.getElementById('dropdown-menu').classList.toggle('show');
}

document.addEventListener('click', () => {
  const menu = document.getElementById('dropdown-menu');
  if (menu) menu.classList.remove('show');
});

// ログインID → Firebaseのメールアドレス。
// 新規登録者は usernames/{ユーザー名} に本物のメールを保存している。無ければ旧方式（仮ドメイン）。
async function resolveLoginEmail(id) {
  if (id.includes('@')) return id; // メールアドレスを直接入力した場合
  try {
    const snap = await getDoc(doc(db, 'usernames', id));
    if (snap.exists() && snap.data().email) return snap.data().email;
  } catch (e) {
    console.warn('Username lookup failed:', e);
  }
  return `${id}@${LOGIN_EMAIL_DOMAIN}`;
}

async function handleLogin(e) {
  e.preventDefault();
  const id = document.getElementById('login-id').value.trim().toLowerCase();
  const pass = document.getElementById('login-pass').value;
  const errorDiv = document.getElementById('login-error');
  try {
    await signInWithEmailAndPassword(auth, await resolveLoginEmail(id), pass);
    errorDiv.style.display = 'none';
  } catch (err) {
    errorDiv.style.display = 'block';
  }
}

async function handleLogout() {
  const menu = document.getElementById('dropdown-menu');
  if (menu) menu.classList.remove('show');
  try {
    await signOut(auth);
    showLogin();
    const overlay = document.getElementById('login-overlay');
    if (overlay) overlay.style.display = 'flex';
  } catch (err) {
    console.error('Logout error:', err);
    alert('ログアウトに失敗しました。通信状況を確認してもう一度お試しください。');
  }
}

/* ---- Firestore リアルタイム同期 ---- */
let unsubs = [];
function stopListeners() { unsubs.forEach(u => u()); unsubs = []; }

function startListeners(isAdmin) {
  stopListeners();
  const onErr = e => { console.error(e); alert('データの同期に失敗しました。権限設定を確認してください。'); };

  // クエリ制限（limit）を付与して過剰なドキュメント読み取り・コストを防止
  unsubs.push(onSnapshot(query(collection(db, 'shifts'), limit(200)), snap => {
    overrides = {};
    snap.forEach(d => {
      const v = d.data();
      overrides[d.id] = { removed: v.removed || [], added: v.added || [] };
    });
    render();
  }, onErr));

  unsubs.push(onSnapshot(query(collection(db, 'counts'), limit(100)), snap => {
    userDayRescheduleCounts = {};
    snap.forEach(d => {
      Object.entries(d.data().c || {}).forEach(([name, n]) => {
        userDayRescheduleCounts[`${d.id}_${name}`] = n;
      });
    });
    render();
  }, onErr));

  unsubs.push(onSnapshot(doc(db, 'config', 'master'), snap => {
    if (snap.exists()) {
      masterConfig = sanitizeMaster(snap.data());
    } else if (isAdmin) {
      setDoc(doc(db, 'config', 'master'), defaultMaster); // 初回だけ初期値を書き込む
    }
    render();
  }, onErr));

  // 練習なし（休業）の日: config/closed = { dates: { 'YYYY-MM-DD': '理由' } }
  unsubs.push(onSnapshot(doc(db, 'config', 'closed'), snap => {
    const dates = snap.exists() ? snap.data().dates : null;
    closedDays = dates && typeof dates === 'object' ? dates : {};
    render();
  }, onErr));

  unsubs.push(onSnapshot(doc(db, 'config', 'settings'), snap => {
    const n = snap.exists() ? snap.data().maxReschedule : undefined;
    maxReschedulePerDay = isValidMaxReschedule(n) ? n : DEFAULT_MAX_RESCHEDULE;
    updateRoleUI();
    render();
  }, onErr));

  if (isAdmin) { // 申請およびユーザー権限一覧は管理者/幹部だけが読める。
    unsubs.push(onSnapshot(query(collection(db, 'requests'), orderBy('id', 'desc'), limit(50)), snap => {
      pendingRequests = snap.docs.map(d => d.data()).sort((a, b) => a.id - b.id);
      render();
    }, onErr));

    unsubs.push(onSnapshot(query(collection(db, 'users'), limit(500)), snap => {
      allUsers = snap.docs.map(d => ({ uid: d.id, ...d.data() }));
      renderRolesList();
      backfillNameClaims(allUsers);
    }, onErr));
  }
}

function canOperateOn(memberName) {
  if (currentUserRole === 'admin' || currentUserRole === 'executive') return true;
  if (!currentMemberName) return false;
  return normName(memberName) === normName(currentMemberName);
}

// ログイン状態を画面に反映する。新規登録の完了後にも呼び直す（登録直後はプロフィール保存前に一度呼ばれるため）
let authApplySeq = 0;
onAuthStateChanged(auth, user => { applyAuthUser(user); });

async function applyAuthUser(user) {
  const seq = ++authApplySeq;
  if (!user) {
    currentUserRole = null;
    currentMemberName = '';
    stopListeners();
    stopPracticeListeners();
    pendingRequests = [];
    updateRoleUI();
    appMode = null; currentTab = 'home'; // 次にログインしたときは機能切り替え画面から
    hideAllViews();
    updateAppChrome();
    const loginId = document.getElementById('login-id');
    const loginPass = document.getElementById('login-pass');
    if (loginId) loginId.value = '';
    if (loginPass) loginPass.value = '';
    // 新規登録に失敗して作りかけのアカウントを削除した場合は、登録画面（エラー表示）のままにする
    const signupPanel = document.getElementById('signup-panel');
    if (!(signupPanel && signupPanel.style.display === 'block')) showLogin();
    const overlay = document.getElementById('login-overlay');
    if (overlay) overlay.style.display = 'flex';
    return;
  }

  let role = 'user';
  let fullName = '';
  let profileMissing = false;
  try {
    const userDocSnap = await getDoc(doc(db, 'users', user.uid));
    if (userDocSnap.exists()) {
      const uData = userDocSnap.data();
      role = computeRole(uData);
      fullName = uData.fullName || '';
    } else {
      const legacyAdminSnap = await getDoc(doc(db, 'admins', user.uid));
      if (legacyAdminSnap.exists()) role = 'admin';
      else profileMissing = true;
    }
  } catch (e) {
    console.warn('Role fetch warning:', e);
  }
  if (seq !== authApplySeq) return; // 後から呼ばれた反映処理を優先（古い結果で上書きしない）

  // 新規登録の途中（プロフィール保存前）は画面を切り替えない。登録完了後に applyAuthUser が呼び直される
  if (profileMissing && signupInProgress) return;

  // アプリ側で削除されたユーザー（プロフィールが無い）はログインさせない。
  if (profileMissing) {
    await signOut(auth);
    const errorDiv = document.getElementById('login-error');
    if (errorDiv) errorDiv.style.display = 'block';
    return;
  }

  // 同名の別アカウントが名前を確保済みなら、一般ユーザーはログイン不可（なりすまし防止）
  if (fullName && !(await ensureNameClaim(user.uid, fullName))) {
    if (role === 'user') {
      alert(`「${fullName}」は別のアカウントで登録されています。\nご本人の場合は幹部・管理者に連絡してください。`);
      await signOut(auth);
      return;
    }
    alert(`「${fullName}」は別のアカウントでも登録されています。\n「管理権限」から重複しているアカウントを確認してください。`);
  }
  if (seq !== authApplySeq) return;

  currentUserRole = role;
  currentMemberName = fullName;

  const overlay = document.getElementById('login-overlay');
  if (overlay) overlay.style.display = 'none';
  const loginPass = document.getElementById('login-pass');
  if (loginPass) loginPass.value = '';

  updateRoleUI();
  startListeners(role === 'admin' || role === 'executive');
  render();
  showSwitcher(); // ログインしたらまず機能切り替え画面
}

function updateRoleUI() {
  const isAdmin = currentUserRole === 'admin';
  const isExec = currentUserRole === 'executive';
  const hasMenu = isAdmin || isExec;
  // 下部タブ・切替ボタンは今の機能に合わせて表示。管理系の項目（.staff-only）は admin / 幹部のみ
  updateAppChrome();
  document.querySelectorAll('.staff-only').forEach(el => {
    el.style.display = hasMenu ? '' : 'none';
  });

  // メニュー画面のプロフィール
  const menuProfile = document.getElementById('menu-profile');
  if (menuProfile) {
    const name = currentMemberName || '（名前未設定）';
    menuProfile.innerHTML = `
      <div class="avatar">${esc(name.charAt(0))}</div>
      <div class="menu-profile-text">
        <div class="menu-profile-name">${esc(name)}</div>
        <div class="menu-profile-sub">${esc(ROLE_LABELS[currentUserRole] || 'ユーザー')} ・ 曜日ごとに${maxReschedulePerDay}回まで振替可能</div>
      </div>`;
  }

  const headerUserInfo = document.getElementById('header-user-info');
  if (headerUserInfo) {
    if (currentMemberName) {
      const roleStr = ROLE_LABELS[currentUserRole] || 'ユーザー';
      headerUserInfo.innerHTML = `<strong>${esc(currentMemberName)}</strong> さん（${roleStr}）| 曜日ごとに${maxReschedulePerDay}回まで振替可能`;
    } else {
      headerUserInfo.textContent = `曜日ごとに1人${maxReschedulePerDay}回まで振替可能`;
    }
  }

  // 幹部もadminと同じメニューを表示（adminへの権限変更は各処理で管理者のみに制限）
}

function closeModal(id) {
  const modal = document.getElementById(id);
  if (modal) modal.style.display = 'none';
}

/* ============ アカウント管理・サインアップ ============ */
const EMAIL_RE = /^[a-zA-Z0-9._%+-]+@[a-zA-Z0-9.-]+\.[a-zA-Z]{2,}$/;
const USERNAME_RE = /^[a-zA-Z0-9_]{3,20}$/;
const RESERVED_USERNAMES = ['admin', 'administrator', 'root', 'system', 'null', 'undefined'];
const ROLE_LABELS = { admin: 'admin', executive: '幹部', user: 'ユーザー' };

let currentMemberName = '';
let allUsers = [];
let signupInProgress = false;

function showSignup() {
  const loginPanel = document.getElementById('login-panel');
  const signupPanel = document.getElementById('signup-panel');
  if (loginPanel) loginPanel.style.display = 'none';
  if (signupPanel) signupPanel.style.display = 'block';
  const subtitle = document.getElementById('login-subtitle');
  if (subtitle) subtitle.textContent = 'アカウントを新規作成します';
  const errDiv = document.getElementById('signup-error');
  if (errDiv) errDiv.style.display = 'none';
}

function showLogin() {
  const loginPanel = document.getElementById('login-panel');
  const signupPanel = document.getElementById('signup-panel');
  if (signupPanel) signupPanel.style.display = 'none';
  if (loginPanel) loginPanel.style.display = 'block';
  const subtitle = document.getElementById('login-subtitle');
  if (subtitle) subtitle.textContent = 'ログインしてシフトシステムを開始します';
}

function signupErrorMessage(err) {
  if (!err) return 'アカウントを作成できませんでした。';
  console.error('Signup error details:', err);
  switch (err.code) {
    case 'auth/email-already-in-use':
      return 'このメールアドレスは既に登録されています。';
    case 'auth/invalid-email':
      return 'メールアドレスの形式が正しくありません。';
    case 'auth/weak-password':
      return 'パスワードは6文字以上で入力してください。';
    case 'auth/admin-restricted-operation':
    case 'auth/operation-not-allowed':
      return 'Firebase Consoleの設定で新規ユーザー登録が制限されています。Firebaseコンソールの[Authentication] → [設定]（またはSign-in method）でメール/パスワード認証および新規登録を許可してください。';
    case 'permission-denied':
      return 'データベースへの書き込み権限がありませんでした。';
    default:
      if (err.message) return `アカウントを作成できませんでした（${err.message}）。`;
      return 'アカウントを作成できませんでした。通信状況を確認してもう一度お試しください。';
  }
}

/* ---- 名前の確保（なりすまし防止） ----
   fullnames/{名前} = { uid }。1つの名前は1アカウントだけが持てる。
   Firestore ルールで「名前を確保しているアカウントだけがその名前のシフトを操作できる」ようにしている。 */
function isValidNameKey(name) {
  return !!name && !name.includes('/') && name !== '.' && name !== '..' && !/^__.*__$/.test(name);
}

// 自分の名前を確保する。確保済み・確保できた場合は true、同名の別アカウントが確保済みなら false
async function ensureNameClaim(uid, fullName) {
  if (!isValidNameKey(fullName)) return true;
  try {
    const ref = doc(db, 'fullnames', fullName);
    const snap = await getDoc(ref);
    if (snap.exists()) return snap.data().uid === uid;
    await setDoc(ref, { uid });
    return true;
  } catch (e) {
    console.warn('Name claim failed:', e); // 通信エラー等ではログインを止めない（操作はルール側で制限される）
    return true;
  }
}

// 既存ユーザー（この仕組みの導入前に登録した人）の名前を、登録が早い順に代理で確保する（admin/幹部、1セッション1回）
let nameClaimsBackfilled = false;
async function backfillNameClaims(users) {
  if (nameClaimsBackfilled || !isStaffRole()) return;
  nameClaimsBackfilled = true;
  try {
    const snap = await getDocs(collection(db, 'fullnames'));
    const claimed = new Set(snap.docs.map(d => d.id));
    const targets = [...users].sort((a, b) => (a.createdAt || 0) - (b.createdAt || 0));
    for (const u of targets) {
      if (!u.fullName || !isValidNameKey(u.fullName) || claimed.has(u.fullName)) continue;
      claimed.add(u.fullName);
      await setDoc(doc(db, 'fullnames', u.fullName), { uid: u.uid });
    }
  } catch (e) {
    console.warn('Name claim backfill failed:', e);
  }
}

async function handleSignup(e) {
  e.preventDefault();
  const errorDiv = document.getElementById('signup-error');
  const btn = document.getElementById('signup-submit');
  const showErr = msg => { if (errorDiv) { errorDiv.textContent = msg; errorDiv.style.display = 'block'; } };

  const fullName = normName(document.getElementById('signup-fullname')?.value || '');
  const email = (document.getElementById('signup-email')?.value || '').trim().toLowerCase();
  const username = (document.getElementById('signup-username')?.value || '').trim().toLowerCase();
  const pass = document.getElementById('signup-pass')?.value || '';

  if (!fullName || fullName.length > 30) { showErr('名前は1〜30文字で入力してください。'); return; }
  if (!isValidNameKey(fullName)) { showErr('名前に「/」などの使用できない文字が含まれています。'); return; }
  if (!EMAIL_RE.test(email) || email.length > 254) { showErr('メールアドレスの形式が正しくありません。'); return; }
  if (email.endsWith('@' + LOGIN_EMAIL_DOMAIN)) { showErr('このメールアドレスは使用できません。'); return; }
  if (!USERNAME_RE.test(username)) { showErr('ユーザーネームは半角英数字と_で3〜20文字で入力してください。'); return; }
  if (RESERVED_USERNAMES.includes(username)) { showErr('このユーザーネームは使用できません。'); return; }
  if (pass.length < 6 || pass.length > 64) { showErr('パスワードは6文字以上で入力してください。'); return; }

  if (btn) btn.disabled = true;
  signupInProgress = true;
  let cred = null;
  let created = false;
  try {
    cred = await createUserWithEmailAndPassword(auth, email, pass);

    try {
      const taken = await getDoc(doc(db, 'usernames', username));
      if (taken.exists() && taken.data().uid !== cred.user.uid) {
        await deleteUser(cred.user);
        showErr('このユーザーネームは既に使われています。別のユーザーネームを入力してください。');
        return;
      }
    } catch (checkErr) {
      console.warn('Username check skipped:', checkErr);
    }

    // 同じ名前は2人目が登録できない（なりすまし防止。最終的な保証は Firestore ルール側）
    try {
      const nameTaken = await getDoc(doc(db, 'fullnames', fullName));
      if (nameTaken.exists() && nameTaken.data().uid !== cred.user.uid) {
        await deleteUser(cred.user);
        showErr('この名前は既に登録されているため、新規作成できません。');
        return;
      }
    } catch (checkErr) {
      console.warn('Name check skipped:', checkErr);
    }

    const batch = writeBatch(db);
    batch.set(doc(db, 'users', cred.user.uid), { fullName, email, username, role: 'user', createdAt: Date.now() });
    batch.set(doc(db, 'usernames', username), { uid: cred.user.uid, email });
    batch.set(doc(db, 'fullnames', fullName), { uid: cred.user.uid });
    await batch.commit();
    created = true;
  } catch (err) {
    console.error('Signup error:', err);
    if (cred && !created) { try { await deleteUser(cred.user); } catch (_) { /* 無視 */ } }
    showErr(signupErrorMessage(err));
  } finally {
    if (btn) btn.disabled = false;
    signupInProgress = false;
  }

  if (created) {
    if (document.getElementById('signup-pass')) document.getElementById('signup-pass').value = '';
    if (document.getElementById('signup-error')) document.getElementById('signup-error').style.display = 'none';
    showLogin(); // 次にログアウトしたときはログイン画面を出す
    // プロフィール保存後に改めてログイン状態を反映（名前・メニューを表示）
    await applyAuthUser(auth.currentUser);
  }
}

function computeRole(userData) {
  if (!userData) return 'user';
  if (userData.role === 'admin' || userData.role === 'executive' || userData.role === 'user') return userData.role;
  return 'user';
}

function openRolesModal() {
  const menu = document.getElementById('dropdown-menu');
  if (menu) menu.classList.remove('show');
  if (!requireStaff()) return;
  renderRolesList();
  const modal = document.getElementById('roles-modal');
  if (modal) modal.style.display = 'flex';
}

function renderRolesList() {
  const listDiv = document.getElementById('roles-list');
  if (!listDiv) return;

  if (!allUsers || allUsers.length === 0) {
    listDiv.innerHTML = '<p style="font-size:13px; color:var(--ink-sub); text-align:center; padding: 20px 0;">登録されているアカウントはありません。</p>';
    return;
  }

  const sorted = [...allUsers].sort((a, b) => (a.fullName || '').localeCompare(b.fullName || '', 'ja'));

  listDiv.innerHTML = sorted.map(u => {
    const role = computeRole(u);
    const detailId = `role-detail-${u.uid}`;
    const isExecViewer = currentUserRole !== 'admin';
    const lockRole = isExecViewer && role === 'admin';  // 幹部はadminの権限を変更できない
    const adminOpt = isExecViewer && role !== 'admin' ? 'disabled' : ''; // 幹部はadminに昇格できない
    return `
      <div class="role-user-card">
        <div class="role-user-row">
          <button class="role-user-name" onclick="toggleUserDetail('${detailId}')">
            ${esc(u.fullName || '（名前未設定）')}
          </button>
          <select class="role-select" ${lockRole ? 'disabled' : ''} onchange="changeUserRole('${esc(u.uid)}', this.value)">
            <option value="admin" ${role === 'admin' ? 'selected' : ''} ${adminOpt}>admin</option>
            <option value="executive" ${role === 'executive' ? 'selected' : ''}>幹部</option>
            <option value="user" ${role === 'user' ? 'selected' : ''}>ユーザー</option>
          </select>
        </div>
        <div class="role-user-detail" id="${detailId}">
          <dl>
            <dt>フルネーム</dt><dd>${esc(u.fullName || '-')}</dd>
            <dt>メール</dt><dd>${esc(u.email || '-')}</dd>
            <dt>ユーザー名</dt><dd>${esc(u.username || '-')}</dd>
          </dl>
          ${u.email ? `<button class="btn-action" style="font-size:11px;" onclick="sendPasswordResetEmailForUser('${esc(u.email)}')">パスワード再設定メールを送信</button>` : ''}
          ${lockRole ? '' : `<button class="btn-action" style="font-size:11px; color:#c0392b;" onclick="deleteUserAccount('${esc(u.uid)}')">このユーザーを削除</button>`}
        </div>
      </div>`;
  }).join('');
}

function toggleUserDetail(id) {
  const el = document.getElementById(id);
  if (el) el.classList.toggle('open');
}

async function changeUserRole(uid, newRole) {
  if (!ROLE_LABELS[newRole]) return;
  if (!requireStaff()) return;
  if (currentUserRole !== 'admin') {
    const target = (allUsers || []).find(x => x.uid === uid);
    if (newRole === 'admin' || (target && computeRole(target) === 'admin')) {
      alert('adminへの権限変更・adminの権限変更は管理者のみ実行できます。');
      renderRolesList();
      return;
    }
  }
  try {
    await setDoc(doc(db, 'users', uid), { role: newRole }, { merge: true });
    alert(`権限を「${ROLE_LABELS[newRole]}」に変更しました。`);
    renderRolesList();
  } catch (err) {
    console.error(err);
    alert('権限の変更に失敗しました。');
  }
}

async function deleteUserAccount(uid) {
  if (!requireStaff()) return;
  const u = (allUsers || []).find(x => x.uid === uid);
  if (!u) return;
  if (currentUserRole !== 'admin' && computeRole(u) === 'admin') {
    alert('adminの削除は管理者のみ実行できます。');
    return;
  }
  if (auth.currentUser && auth.currentUser.uid === uid) {
    alert('自分自身は削除できません。');
    return;
  }
  const ok = await askConfirm(`「${u.fullName || u.username || uid}」を削除しますか？\nこのユーザーはログインできなくなります。\n（Firebase Consoleの Authentication からも削除すると完全に消えます）`);
  if (!ok) return;
  try {
    const batch = writeBatch(db);
    batch.delete(doc(db, 'users', uid));
    if (u.username) batch.delete(doc(db, 'usernames', u.username));
    // このユーザーが確保していた名前を解放（同名の本人が登録・ログインできるように）
    if (u.fullName && isValidNameKey(u.fullName)) {
      try {
        const claim = await getDoc(doc(db, 'fullnames', u.fullName));
        if (claim.exists() && claim.data().uid === uid) batch.delete(claim.ref);
      } catch (e) {
        console.warn('Name claim lookup failed:', e);
      }
    }
    await batch.commit();
    alert('ユーザーを削除しました。');
  } catch (err) {
    console.error(err);
    alert('ユーザーの削除に失敗しました。');
  }
}

async function sendPasswordResetEmailForUser(email) {
  if (!email) return;
  if (!confirm(`${email} 宛にパスワード再設定メールを送信しますか？`)) return;
  try {
    await sendPasswordResetEmail(auth, email);
    alert(`${email} に再設定用のメールを送信しました。`);
  } catch (err) {
    console.error(err);
    alert('パスワード再設定メールの送信に失敗しました。');
  }
}

let editingMasterConfig = {};

function openMasterConfig() {
  const menu = document.getElementById('dropdown-menu');
  if (menu) menu.classList.remove('show');
  if (!requireStaff()) return;
  editingMasterConfig = clone(masterConfig);
  renderMasterConfigInputs();
  const modal = document.getElementById('master-modal');
  if (modal) modal.style.display = 'flex';
}

function renderMasterConfigInputs() {
  const container = document.getElementById('master-inputs');
  if (!container) return;

  const suggestions = new Set();
  (allUsers || []).forEach(u => { if (u.fullName) suggestions.add(u.fullName); });
  OPEN_DAYS.forEach(d => {
    (masterConfig[d] || []).forEach(name => suggestions.add(name));
  });

  const datalistHtml = `<datalist id="master-name-suggestions">` +
    Array.from(suggestions).map(n => `<option value="${esc(n)}"></option>`).join('') +
    `</datalist>`;

  const daysHtml = OPEN_DAYS.map(d => {
    const members = editingMasterConfig[d] || [];
    const chipsHtml = members.map((name, idx) => `
      <span class="master-chip">
        ${esc(name)}
        <button type="button" onclick="removeMasterMember('${d}', ${idx})">×</button>
      </span>
    `).join('');

    return `
      <div class="form-group master-day-group">
        <label>${esc(d)}曜日の固定メンバー (${members.length}名)</label>
        <div class="master-chips-container">${chipsHtml}</div>
        <div class="master-add-row">
          <input type="text" id="master-input-${d}" list="master-name-suggestions" placeholder="名前を入力（候補から選択）" onkeydown="if(event.key==='Enter'){event.preventDefault();addMasterMember('${d}');}">
          <button type="button" class="btn-action" onclick="addMasterMember('${d}')">追加</button>
        </div>
      </div>
    `;
  }).join('');

  container.innerHTML = datalistHtml + daysHtml;
}

function addMasterMember(day) {
  const input = document.getElementById(`master-input-${day}`);
  if (!input) return;
  const val = normName(input.value);
  if (!val) return;

  if (!editingMasterConfig[day]) editingMasterConfig[day] = [];
  if (!editingMasterConfig[day].includes(val)) {
    editingMasterConfig[day].push(val);
  }
  renderMasterConfigInputs();
  setTimeout(() => {
    const nextInput = document.getElementById(`master-input-${day}`);
    if (nextInput) nextInput.focus();
  }, 50);
}

function removeMasterMember(day, idx) {
  if (editingMasterConfig[day] && editingMasterConfig[day][idx] !== undefined) {
    editingMasterConfig[day].splice(idx, 1);
    renderMasterConfigInputs();
  }
}

function saveMasterConfig() {
  if (!requireStaff()) return;
  masterConfig = sanitizeMaster(editingMasterConfig);
  dirty.master = true;
  closeModal('master-modal');
  saveStorage();
  alert('固定パターンを更新しました！\n（個別変更は維持されます）');
}

/* ============ 描画 ============ */
function renderTabs() {
  const weekDays = getWeekDays(currentMonday);
  const first = weekDays[0];
  document.getElementById('week-title').textContent = `${first.getFullYear()}年 ${first.getMonth() + 1}月`;
  document.getElementById('jump-date').value = selectedDateStr;

  document.getElementById('day-tabs').innerHTML = weekDays.map(d => {
    const dateStr = formatDate(d);
    const count = getShiftObjectsForDate(dateStr).length;
    return `
      <div class="tab-item ${dateStr === selectedDateStr ? 'active' : ''}" data-date="${esc(dateStr)}">
        <div>${esc(WEEKDAYS[d.getDay()])}</div>
        <span class="tab-date">${d.getDate()}</span>
        <span class="badge">${isClosedDay(dateStr) ? '休業' : `${count}人`}</span>
      </div>`;
  }).join('');
}

function renderContent() {
  const members = getShiftObjectsForDate(selectedDateStr);
  const count = members.length;
  const dayName = getDayName(selectedDateStr);

  const reqCount = pendingRequests.length;
  const menuBadge = document.getElementById('menu-badge');
  if (menuBadge) {
    menuBadge.textContent = reqCount;
    menuBadge.style.display = isStaffRole() && reqCount > 0 ? '' : 'none';
  }
  const reqBadge = document.getElementById('dropdown-req-badge');
  if (reqBadge) {
    reqBadge.textContent = reqCount;
    reqBadge.classList.toggle('zero', reqCount === 0);
  }

  const statusBox = document.getElementById('status-container');
  const closed = isClosedDay(selectedDateStr);
  // 幹部・管理者は、この日を「練習なし」にする／解除するボタン
  const closeToggle = isStaffRole() && OPEN_DAYS.includes(dayName)
    ? `<button class="btn-action closed-toggle${closed ? '' : ' btn-cancel'}" onclick="toggleClosedDay()">${closed ? '練習なしを解除' : 'この日を練習なしにする'}</button>`
    : '';
  const addBtn = document.getElementById('add-btn');
  if (addBtn) addBtn.disabled = closed;
  if (closed) {
    const reason = closedReason(selectedDateStr);
    statusBox.innerHTML = `
      <div class="status-card closed">
        <div class="status-title">🚫 練習なし${reason ? `（${esc(reason)}）` : ''}</div>
        <div class="status-desc">この日は練習がありません。振替先・自由練習には選べません。</div>
      </div>${closeToggle}`;
  } else if (count < MIN_STAFF) {
    statusBox.innerHTML = `
      <div class="status-card danger">
        <div class="status-title">⚠️ 人員不足 (${count}/${MIN_STAFF}名)</div>
        <div class="status-desc">${MIN_STAFF}名を下回っているため、代理を立てる必要があります。</div>
      </div>`;
  } else if (count < MAX_STAFF) {
    statusBox.innerHTML = `
      <div class="status-card success">
        <div class="status-title">〇 練習OK (${count}名)</div>
        <div class="status-desc">最大${MAX_STAFF}名まで「自由練習」として参加可能です。</div>
      </div>`;
  } else {
    statusBox.innerHTML = `
      <div class="status-card warning">
        <div class="status-title">満員 (${MAX_STAFF}/${MAX_STAFF}名)</div>
        <div class="status-desc">これ以上自由練習を追加できません。</div>
      </div>`;
  }
  if (!closed && closeToggle) statusBox.insertAdjacentHTML('beforeend', closeToggle);

  // 自分の名前は常に一番上に表示（data-index は元の並びの番号のまま保つ）
  const isMine = item => !!currentMemberName && normName(item.name) === normName(currentMemberName);
  const ordered = members
    .map((item, index) => ({ item, index }))
    .sort((a, b) => Number(isMine(b.item)) - Number(isMine(a.item)) || a.index - b.index);

  document.getElementById('member-list').innerHTML = ordered.map(({ item, index }) => {
    // 振替枠の人は振替元の曜日枠で数える（その日の曜日枠ではない）
    const isTransferItem = item.type === 'transfer' || item.type === 'special_transfer';
    const slotDay = isTransferItem && item.originDate ? getDayName(item.originDate) : dayName;
    const used = getRescheduleUsed(item.name, slotDay);
    const remaining = Math.max(0, maxReschedulePerDay - used);
    // 自由練習は振替回数と関係ないので残数を出さない
    const subLine = item.type === 'free'
      ? ''
      : `<span class="member-sub">${esc(slotDay)}曜枠 振替残: ${remaining} / ${maxReschedulePerDay} 回</span>`;

    let tag = '';
    if (item.type === 'transfer') {
      tag = `<span class="tag-type tag-transfer">振替枠 (${esc(item.originDate)}から)</span>`;
    } else if (item.type === 'free') {
      tag = '<span class="tag-type tag-free">自由練習</span>';
    } else if (item.type === 'special_transfer') {
      tag = '<span class="tag-type tag-special">特別振替枠</span>';
    }

    let actions = '';
    if (canOperateOn(item.name)) {
      const specialBtn = `<button class="btn-action" style="border-color:#52796f; color:#52796f;" data-action="special" data-index="${index}">特例申請</button>`;
      if (item.type === 'free') {
        actions = `<button class="btn-action btn-cancel" data-action="remove-free" data-index="${index}">削除</button>`;
      } else if (item.type === 'transfer' || item.type === 'special_transfer') {
        // 振替し直しは今いる日が当日でなければ可。取消は getCancelBlockMsg の条件（振替元が当日でも上限未満なら可）
        const retransferBtn = isSameDayLocked(selectedDateStr)
          ? ''
          : `<button class="btn-action" data-action="reschedule" data-index="${index}">振替し直す</button>`;
        const cancelBtn = getCancelBlockMsg(item.originDate, selectedDateStr)
          ? ''
          : `<button class="btn-action btn-cancel" data-action="cancel-transfer" data-index="${index}">振替取消</button>`;
        actions = (retransferBtn || cancelBtn) ? retransferBtn + cancelBtn : specialBtn;
      } else {
        actions = isSameDayLocked(selectedDateStr)
          ? specialBtn
          : `<button class="btn-action" data-action="reschedule" data-index="${index}">振替</button>${specialBtn}`;
      }
    }

    return `
      <div class="member-card${isMine(item) ? ' mine' : ''}">
        <div class="member-info">
          <div><span class="member-name">${esc(item.name)}</span>${tag}</div>
          ${subLine}
        </div>
        <div class="action-group">${actions}</div>
      </div>`;
  }).join('');

  document.getElementById('add-btn').disabled = count >= MAX_STAFF;
}

/* ============ ダッシュボード・月間カレンダー ============ */
let currentCalendarYear = new Date().getFullYear();
let currentCalendarMonth = new Date().getMonth();

function changeCalendarMonth(delta) {
  currentCalendarMonth += delta;
  if (currentCalendarMonth < 0) {
    currentCalendarMonth = 11;
    currentCalendarYear--;
  } else if (currentCalendarMonth > 11) {
    currentCalendarMonth = 0;
    currentCalendarYear++;
  }
  renderCalendar();
}

function renderCalendar() {
  const titleEl = document.getElementById('calendar-month-title');
  if (titleEl) titleEl.textContent = `${currentCalendarYear}年${currentCalendarMonth + 1}月`;

  const gridEl = document.getElementById('calendar-grid');
  if (!gridEl) return;

  const firstDay = new Date(currentCalendarYear, currentCalendarMonth, 1);
  const lastDay = new Date(currentCalendarYear, currentCalendarMonth + 1, 0);
  const totalDays = lastDay.getDate();
  const startDayOfWeek = firstDay.getDay();

  const todayStr = formatDate(new Date());
  let html = '';

  for (let i = 0; i < startDayOfWeek; i++) {
    html += `<div class="cal-cell other-month"></div>`;
  }

  for (let day = 1; day <= totalDays; day++) {
    const d = new Date(currentCalendarYear, currentCalendarMonth, day);
    const dateStr = formatDate(d);
    const dayOfWeek = d.getDay();
    const isToday = dateStr === todayStr;
    const isSun = dayOfWeek === 0;
    const isSat = dayOfWeek === 6;

    let cellClass = 'cal-cell';
    if (isToday) cellClass += ' is-today';
    if (isSun) cellClass += ' is-sunday';
    if (isSat) cellClass += ' is-saturday';

    if (isSun) {
      html += `
        <div class="cal-cell is-sunday">
          <span class="cal-date-num">${day}</span>
          <span class="cal-badge count-off">休み</span>
        </div>`;
    } else if (isClosedDay(dateStr)) {
      // 練習なし（休業）の日。タップすると振替画面（幹部・管理者はここで解除できる）
      html += `
        <div class="${cellClass} is-closed" onclick="onCalendarDateClick('${dateStr}')">
          <span class="cal-date-num">${day}</span>
          <span class="cal-badge count-closed">練習なし</span>
        </div>`;
    } else {
      const staffList = getShiftObjectsForDate(dateStr);
      const count = staffList.length;
      let badgeClass = 'count-ok';
      if (count < MIN_STAFF) badgeClass = 'count-low';
      else if (count >= MAX_STAFF) badgeClass = 'count-full';

      html += `
        <div class="${cellClass}" onclick="onCalendarDateClick('${dateStr}')">
          <span class="cal-date-num">${day}</span>
          <span class="cal-badge ${badgeClass}">${count}名</span>
        </div>`;
    }
  }

  gridEl.innerHTML = html;
}

function onCalendarDateClick(dateStr) {
  switchView('shift-detail', dateStr);
}

/* ---- 機能切り替え・下部タブ ----
   ログイン直後は機能切り替え画面。振替連絡を選ぶと下部タブ付きの画面、練習ノートを選ぶと練習ノート専用の画面になる */

function hideAllViews() {
  [...Object.values(TAB_VIEWS), 'switcher-view', 'practice-view', 'shift-detail-view'].forEach(id => {
    const el = document.getElementById(id);
    if (el) el.style.display = 'none';
  });
  document.body.classList.remove('in-detail');
}

// アプリバーのタイトル・切替ボタン・下部タブを今の機能に合わせる
function updateAppChrome() {
  const signedIn = !!currentUserRole;
  const tabBar = document.getElementById('tab-bar');
  if (tabBar) tabBar.style.display = signedIn && appMode === 'shift' ? '' : 'none';
  const switchBtn = document.getElementById('app-switch-btn');
  if (switchBtn) switchBtn.style.display = signedIn && (appMode === 'shift' || appMode === 'practice') ? '' : 'none';
  const title = document.getElementById('app-bar-title');
  if (title) title.textContent = APP_TITLES[appMode] || APP_TITLES.shift;
  document.body.classList.toggle('mode-practice', appMode === 'practice');
  document.body.classList.toggle('mode-switcher', appMode === 'switcher');
}

// 機能切り替え画面を表示（ログイン直後・アプリバーの切替ボタン）
function showSwitcher() {
  appMode = 'switcher';
  if (practiceUnsub) { practiceUnsub(); practiceUnsub = null; }
  hideAllViews();
  const hello = document.getElementById('switcher-hello-name');
  if (hello) hello.textContent = currentMemberName ? `${currentMemberName}さん、こんにちは` : 'ようこそ';
  // 練習ノートは準備中のため、幹部・管理者以外は「Coming soon」表示で入れない
  const soon = !isStaffRole();
  const practiceTile = document.getElementById('practice-app-tile');
  if (practiceTile) {
    practiceTile.classList.toggle('is-soon', soon);
    practiceTile.setAttribute('aria-disabled', soon ? 'true' : 'false');
  }
  const soonBadge = document.getElementById('practice-soon-badge');
  if (soonBadge) soonBadge.style.display = soon ? '' : 'none';
  const el = document.getElementById('switcher-view');
  if (el) el.style.display = '';
  updateAppChrome();
  window.scrollTo(0, 0);
}

// 機能を選んで開く
function enterApp(mode) {
  if (mode === 'practice') {
    if (!isStaffRole()) return; // 準備中（Coming soon）

    appMode = 'practice';
    hideAllViews();
    const el = document.getElementById('practice-view');
    if (el) el.style.display = '';
    updateAppChrome();
    window.scrollTo(0, 0);
    startPracticeListener();
    return;
  }
  appMode = 'shift';
  currentTab = 'home';
  updateAppChrome();
  restoreView();
}

// 振替連絡の今のタブを表示し直す
function restoreView() {
  hideAllViews();
  const el = document.getElementById(TAB_VIEWS[currentTab]);
  if (el) el.style.display = '';
  updateTabBar(currentTab);
  window.scrollTo(0, 0);
}

function updateTabBar(activeTab) {
  document.querySelectorAll('.tab-btn').forEach(btn => {
    const on = btn.dataset.tab === activeTab;
    btn.classList.toggle('active', on);
    if (on) btn.setAttribute('aria-current', 'page');
    else btn.removeAttribute('aria-current');
  });
}

// 下部タブを押したら、そのタブの画面を表示
function showTab(tab) {
  currentTab = TAB_VIEWS[tab] ? tab : 'home';
  restoreView();
}

// 'dashboard' は直前のタブに戻る。'shift-detail' はその日の振替画面を開く
function switchView(viewName, targetDateStr) {
  if (targetDateStr) jumpToDate(targetDateStr);
  if (viewName === 'dashboard') {
    restoreView();
    return;
  }
  const detailEl = document.getElementById('shift-detail-view');
  if (!detailEl) return;
  hideAllViews();
  detailEl.style.display = '';
  document.body.classList.add('in-detail');
  window.scrollTo(0, 0);
}

// 履歴に出す振替の一覧（一般ユーザーは自分の分のみ。幹部/adminは全員分）
function getVisibleTransfers() {
  const transfers = [];
  Object.entries(overrides).forEach(([dateStr, obj]) => {
    (obj.added || []).forEach(item => {
      if (typeof item === 'object' && (item.type === 'transfer' || item.type === 'special_transfer') && item.originDate) {
        transfers.push({
          name: item.name,
          originDate: item.originDate,
          targetDate: dateStr,
          type: item.type
        });
      }
    });
  });
  const mine = n => !!currentMemberName && normName(n) === normName(currentMemberName);
  return isStaffRole() ? transfers : transfers.filter(t => mine(t.name));
}

function transferCardHtml(t) {
  return `
      <div class="transfer-card">
        <div class="transfer-card-header">
          <span class="transfer-member-name">${esc(t.name)}${t.type === 'special_transfer' ? '<span class="tag-type tag-special">特別振替</span>' : ''}</span>
          ${canOperateOn(t.name) && !getCancelBlockMsg(t.originDate, t.targetDate) ? `<button class="btn-action btn-cancel" data-hist-cancel data-name="${esc(t.name)}" data-origin="${esc(t.originDate)}" data-target="${esc(t.targetDate)}" data-type="${esc(t.type || 'transfer')}">取消</button>` : ''}
        </div>
        <div class="transfer-route">
          <span class="date-pill origin">${esc(t.originDate)}</span>
          <span class="route-arrow">➔</span>
          <span class="date-pill target">${esc(t.targetDate)}</span>
        </div>
      </div>`;
}

// すべての履歴を月ごとに区切って表示（振替先の日付の月・新しい順）
function renderAllHistory() {
  const container = document.getElementById('all-history-list');
  if (!container) return;
  const list = getVisibleTransfers();
  container.innerHTML = list.length === 0
    ? '<div class="empty-state">現在、振替の履歴はありません</div>'
    : monthGroupedHistoryHtml(list);
}

function monthGroupedHistoryHtml(transfers) {
  const list = [...transfers].sort((a, b) => b.targetDate.localeCompare(a.targetDate));
  const byMonth = new Map();
  list.forEach(t => {
    const key = t.targetDate.slice(0, 7);
    if (!byMonth.has(key)) byMonth.set(key, []);
    byMonth.get(key).push(t);
  });
  return [...byMonth.entries()].map(([key, items]) => {
    const [y, m] = key.split('-');
    return `
      <div style="margin-bottom:16px;">
        <div style="font-weight:700; font-size:14px; color:var(--green-deep); padding:6px 0; border-bottom:2px solid var(--line); margin-bottom:8px;">
          ${y}年${Number(m)}月 <span style="font-size:12px; color:var(--ink-sub); font-weight:600;">（${items.length}件）</span>
        </div>
        <div class="transfer-list">${items.map(transferCardHtml).join('')}</div>
      </div>`;
  }).join('');
}

function openAllHistory() {
  renderAllHistory();
  document.getElementById('all-history-modal').style.display = 'flex';
}

function renderTransferHistory() {
  const container = document.getElementById('transfer-history-list');
  if (!container) return;

  const staff = isStaffRole();
  const visible = getVisibleTransfers();

  // 「すべて見る」画面を開いている間は、そちらも最新に更新
  const allModal = document.getElementById('all-history-modal');
  if (allModal && allModal.style.display === 'flex') renderAllHistory();

  const title = document.getElementById('transfer-history-title');
  if (title) title.textContent = staff ? '振替状況・履歴' : '自分の振替状況・履歴';

  const pendingHtml = staff
    ? pendingRequests.filter(r => r.type === 'extension_transfer').map(req => `
      <div class="transfer-card" style="border-color: var(--amber, #d9a441);">
        <div class="transfer-card-header">
          <span class="transfer-member-name">${esc(req.name)}</span>
          <span class="request-type-badge req-special">振替日程延長申請（承認待ち）</span>
        </div>
        <div class="transfer-route">
          <span class="date-pill origin">${esc(req.originalDate)}</span>
          <span class="route-arrow">➔</span>
          <span class="date-pill target">${esc(req.targetDate)}</span>
        </div>
        ${requestRetransferNote(req) ? `<div style="font-size:11px; color:var(--text-sub); margin-top:4px;">${requestRetransferNote(req)}</div>` : ''}
        <div class="request-reason">理由: ${esc(req.reason)}</div>
        <div style="display:flex; gap:6px; justify-content:flex-end; margin-top:8px;">
          <button class="btn-action btn-cancel" data-req-action="reject" data-id="${Number(req.id)}">却下</button>
          <button class="btn-main" style="padding: 6px 12px; font-size:12px; flex:initial;" data-req-action="approve" data-id="${Number(req.id)}">承認</button>
        </div>
      </div>`).join('')
    : '';

  if (visible.length === 0 && !pendingHtml) {
    container.innerHTML = `<div class="empty-state">現在、振替の履歴はありません</div>`;
    return;
  }

  // 管理者・幹部は全員分の振替（特別振替を含む）を最初から月別で全件表示
  if (staff) {
    container.innerHTML = pendingHtml + (visible.length
      ? monthGroupedHistoryHtml(visible)
      : '<div class="empty-state">現在、振替の履歴はありません</div>');
    return;
  }

  const recent = visible.slice(-5).reverse();
  const moreBtn = visible.length > 5
    ? `<button type="button" class="link-btn" onclick="openAllHistory()">すべて見る（${visible.length}件・月別）</button>`
    : '';
  container.innerHTML = pendingHtml + recent.map(transferCardHtml).join('') + moreBtn;
}

/* ============ マイシフト・自分の振替 ============ */
let quickSelectedOriginDate = '';
let quickSelectedTargetDate = '';
let quickBaseOrigin = '';      // 振替の基準日（振替し直しなら最初の振替元）
let quickIsRetransfer = false; // 振替済みの枠を振替し直しているか
let quickBlocked = false;      // 上限・最低人数で振替自体ができない状態
let quickExtensionMode = false; // 振替日程延長申請モード

function renderMyShift() {
  const container = document.getElementById('my-shift-container');
  const userBadge = document.getElementById('my-shift-user-badge');
  if (!container) return;

  if (!currentMemberName) {
    if (userBadge) userBadge.textContent = '未ログイン';
    container.innerHTML = `
      <div style="text-align: center; padding: 24px 16px; color: var(--text-sub); font-size: 13px;">
        ログインすると、ここにあなたの練習予定と振替ボタンが表示されます。
      </div>`;
    return;
  }

  const roleLabel = ROLE_LABELS[currentUserRole] || 'ユーザー';
  if (userBadge) {
    userBadge.textContent = `${esc(currentMemberName)}（${roleLabel}）`;
  }

  // 担当曜日（固定枠）の確認
  const myFixedDays = OPEN_DAYS.filter(d => (masterConfig[d] || []).map(normName).includes(normName(currentMemberName)));

  // 各曜日の振替残数
  const countsHtml = OPEN_DAYS.map(d => {
    const isMyDay = myFixedDays.includes(d);
    const used = getRescheduleUsed(currentMemberName, d);
    const remaining = Math.max(0, maxReschedulePerDay - used);
    if (!isMyDay && used === 0) return '';
    return `<span class="count-pill">${esc(d)}曜枠: <strong>残${remaining}回</strong> (${used}/${maxReschedulePerDay}使用)</span>`;
  }).filter(Boolean).join('');

  // 今後42日（6週間）の予定を走査して自分のシフトを収集（各曜日 直近 MY_SHIFT_PER_DAY 件まで）
  const today = new Date();
  today.setHours(0, 0, 0, 0);
  const mySchedules = [];
  const perDayCount = {};

  for (let i = 0; i < 42; i++) {
    const d = new Date(today);
    d.setDate(today.getDate() + i);
    if (d.getDay() === 0) continue; // 日曜日は活動なし

    const dateStr = formatDate(d);
    const dayName = getDayName(dateStr);
    if ((perDayCount[dayName] || 0) >= MY_SHIFT_PER_DAY) continue;
    const members = getShiftObjectsForDate(dateStr);
    const myItem = members.find(m => normName(m.name) === normName(currentMemberName));

    if (myItem) {
      perDayCount[dayName] = (perDayCount[dayName] || 0) + 1;
      mySchedules.push({
        dateStr,
        dayName,
        d,
        item: myItem,
        totalStaff: members.length
      });
    }
  }

  let scheduleListHtml = '';
  if (mySchedules.length === 0) {
    scheduleListHtml = `
      <div style="text-align: center; padding: 24px 16px; background: #fff; border: 1px dashed var(--line); border-radius: 10px;">
        <p style="font-size: 13px; font-weight: bold; color: var(--text);">直近の練習予定が登録されていません</p>
        <p style="font-size: 11px; color: var(--text-sub); margin-top: 4px;">
          担当の曜日（固定枠）は幹部・管理者が設定します。
        </p>
      </div>`;
  } else {
    scheduleListHtml = `
      <div class="my-schedule-list">
        ${mySchedules.map(({ dateStr, dayName, d, item, totalStaff }) => {
      let typeTag = '';
      const isTransfer = item.type === 'transfer' || item.type === 'special_transfer';
      const isFree = item.type === 'free';
      const isFixed = item.type === 'fixed' || (!isTransfer && !isFree);

      if (isTransfer) {
        typeTag = `<span class="tag-type tag-transfer">振替枠 (${esc(item.originDate || '')}から)</span>`;
      } else if (isFree) {
        typeTag = `<span class="tag-type tag-free">自由練習</span>`;
      } else {
        typeTag = `<span class="tag-type tag-fixed">固定枠</span>`;
      }

      // 人数チェック（回答A2: 6人ジャストなら振替時に代理が必要）
      const staffStatusBadge = isClosedDay(dateStr)
        ? `<span style="color:var(--text-sub); font-size:11px; font-weight:bold;">🚫 練習なし${closedReason(dateStr) ? `（${esc(closedReason(dateStr))}）` : ''}</span>`
        : totalStaff < MIN_STAFF
        ? `<span style="color:var(--danger); font-size:11px; font-weight:bold;">⚠️ 人員不足 (${totalStaff}名)</span>`
        : totalStaff === MIN_STAFF
          ? `<span style="color:var(--warning); font-size:11px; font-weight:bold;">⚠️ 6名参加中 (振替は要代理)</span>`
          : `<span style="color:var(--primary); font-size:11px;">〇 練習 ${totalStaff}名</span>`;

      let actionButtons = '';
      const detailBtn = `
              <button class="btn-action" style="font-size:11px; border-color:var(--line); color:var(--text-sub);" onclick="jumpToShiftDetail('${esc(dateStr)}')">
                詳細・特例申請
              </button>`;
      const sameDayNote = `<span style="font-size:11px; color:var(--text-sub);">当日の振替・取消は不可</span>`;
      if (isFixed) {
        actionButtons = isSameDayLocked(dateStr) ? sameDayNote + detailBtn : `
              <button class="btn-reschedule-quick" onclick="openQuickRescheduleModal('${esc(dateStr)}')">
                ⇄ この日を振替する
              </button>${detailBtn}`;
      } else if (isTransfer) {
        // 振替し直しは今いる日が当日でなければ可。取消は getCancelBlockMsg の条件（振替元が当日でも上限未満なら可）
        const retransferBtn = !isSameDayLocked(dateStr) && item.originDate ? `
              <button class="btn-reschedule-quick" onclick="openQuickRescheduleModal('${esc(dateStr)}')">
                ⇄ 振替し直す
              </button>` : '';
        const cancelBtn = !getCancelBlockMsg(item.originDate, dateStr) ? `
              <button class="btn-action btn-cancel" style="font-size:12px;" onclick="cancelReschedule({ name: '${esc(currentMemberName)}', originDate: '${esc(item.originDate || '')}', type: '${esc(item.type)}' }, '${esc(dateStr)}')">
                振替取消（${esc(item.originDate || '元の日')}に戻す）
              </button>` : '';
        actionButtons = (retransferBtn || cancelBtn) ? retransferBtn + cancelBtn : sameDayNote + detailBtn;
      } else if (isFree) {
        actionButtons = `
              <button class="btn-action btn-cancel" style="font-size:12px;" onclick="removeFreeShift({ name: '${esc(currentMemberName)}', originDate: '${esc(dateStr)}', type: 'free' })">
                自由練習を削除
              </button>`;
      }

      return `
            <div class="my-schedule-item">
              <div class="my-schedule-header">
                <div class="date-tile${dayName === '土' ? ' sat' : ''}">
                  <span class="date-tile-month">${d.getMonth() + 1}月</span>
                  <span class="date-tile-day">${d.getDate()}</span>
                  <span class="date-tile-week">${esc(dayName)}</span>
                </div>
                <div class="my-schedule-info">
                  <div class="my-schedule-date">${typeTag}</div>
                  ${staffStatusBadge}
                </div>
              </div>
              <div class="my-schedule-actions">
                ${actionButtons}
              </div>
            </div>`;
    }).join('')}
      </div>`;
  }

  container.innerHTML = `
    <div class="my-profile-banner">
      <div class="my-profile-info">
        <div class="my-avatar-icon">${esc(currentMemberName.charAt(0))}</div>
        <div>
          <div class="my-name-text">
            ${esc(currentMemberName)}
            <span class="my-role-badge">${roleLabel}</span>
          </div>
          <div style="font-size: 11px; color: var(--text-sub); margin-top: 2px;">
            固定練習: ${myFixedDays.length > 0 ? myFixedDays.map(d => d + '曜').join('・') : '未設定'}
          </div>
        </div>
      </div>
      <div class="my-counts-badges">
        ${countsHtml || '<span class="count-pill">振替回数: 未使用</span>'}
      </div>
    </div>
    ${scheduleListHtml}
  `;
}

// originDateStr: 今その人がいる日（振替済みの枠なら振替先の日）
function openQuickRescheduleModal(originDateStr) {
  if (isSameDayLocked(originDateStr)) {
    alert(SAME_DAY_LOCK_MSG);
    return;
  }
  const members = getShiftObjectsForDate(originDateStr);
  const myItem = members.find(m => normName(m.name) === normName(currentMemberName));
  quickIsRetransfer = isRetransferItem(myItem);
  quickBaseOrigin = getBaseOrigin(myItem, originDateStr);
  quickSelectedOriginDate = originDateStr;
  quickSelectedTargetDate = '';

  const originLabel = document.getElementById('quick-reschedule-origin-label');
  const fmt = s => {
    const d = new Date(s.replace(/-/g, '/'));
    return `${d.getFullYear()}年${d.getMonth() + 1}月${d.getDate()}日 (${getDayName(s)})`;
  };
  if (originLabel) {
    originLabel.textContent = quickIsRetransfer
      ? `${fmt(originDateStr)}（振替済み・元の練習日 ${fmt(quickBaseOrigin)}）`
      : fmt(originDateStr);
  }

  const warningDiv = document.getElementById('quick-reschedule-warning');
  const submitBtn = document.getElementById('quick-reschedule-submit-btn');
  const totalStaff = members.length;
  const dayName = getDayName(quickBaseOrigin);
  const used = getRescheduleUsed(currentMemberName, dayName);

  let isBlocked = false;
  let warnMsg = '';

  // 振替上限チェック（振替し直しは回数を消費しないので対象外）
  if (!quickIsRetransfer && currentUserRole !== 'admin' && used >= maxReschedulePerDay) {
    isBlocked = true;
    warnMsg = `【${dayName}曜日枠】の振替上限（${maxReschedulePerDay}回）に達しています。これ以上振替できません。特別振替が必要な場合は「特例申請」を行ってください。`;
  }
  // 回答A2の人数制限チェック（従来通り6名未満になる場合は振替を禁止）
  else if (currentUserRole !== 'admin' && totalStaff - 1 < MIN_STAFF) {
    isBlocked = true;
    warnMsg = `現在 ${originDateStr} は参加者が ${totalStaff} 名です。振替すると ${totalStaff - 1} 名となり、最低人数（${MIN_STAFF}名）を下回るため振替できません。先に代理メンバーを立ててください。`;
  }

  const notOpen = getTransferNotOpenMsg(quickBaseOrigin);
  const retransferNote = quickIsRetransfer
    ? `<div class="staff-alert-banner" style="background:var(--sky-tint); border-color:var(--sky); color:#075985;">⇄ 振替し直しです。振替可能期間は元の練習日（${esc(quickBaseOrigin)}）が基準で、振替回数は消費しません。</div>`
    : '';
  if (warningDiv) {
    if (isBlocked) {
      warningDiv.innerHTML = `<div class="staff-alert-banner">⚠️ <strong>振替不可:</strong><br>${esc(warnMsg)}</div>`;
    } else if (notOpen) {
      warningDiv.innerHTML = retransferNote + `<div class="staff-alert-banner">⏰ ${esc(notOpen)}<br>受付時間外でも「振替日程延長」の申請は可能です。</div>`;
    } else {
      warningDiv.innerHTML = retransferNote;
    }
  }

  quickBlocked = isBlocked;
  if (submitBtn) {
    submitBtn.disabled = isBlocked;
  }
  const extToggle = document.getElementById('quick-ext-toggle');
  if (extToggle) extToggle.style.display = isBlocked ? 'none' : '';
  setQuickExtensionMode(false);

  // 候補日リスト（今日以降の活動日をピックアップ）
  renderQuickTargetDatesGrid(quickBaseOrigin, originDateStr);

  const customDateInput = document.getElementById('quick-reschedule-custom-date');
  if (customDateInput) {
    customDateInput.value = '';
    setMinDate('quick-reschedule-custom-date');
  }

  document.getElementById('quick-reschedule-origin-date').value = originDateStr;
  document.getElementById('quick-selected-target-date').value = '';
  updateQuickDateMessage();

  const modal = document.getElementById('quick-reschedule-modal');
  if (modal) modal.style.display = 'flex';
}

// originDateStr: 基準日（最初の振替元）、fromDateStr: 今いる日（振替し直しのときだけ異なる）
function renderQuickTargetDatesGrid(originDateStr, fromDateStr = originDateStr) {
  const grid = document.getElementById('quick-target-dates-grid');
  if (!grid) return;

  // 振替可能期間（振替元の前後 TRANSFER_WINDOW_DAYS 日）の活動日を候補にする
  const today = formatDate(new Date());
  const w = getTransferWindow(originDateStr);
  const fixedDays = getFixedDays(currentMemberName);
  const candidates = [];

  for (let dateStr = w.min; dateStr <= w.max; dateStr = addDays(dateStr, 1)) {
    if (dateStr < today || dateStr === originDateStr || dateStr === fromDateStr) continue;
    const dayName = getDayName(dateStr);
    if (dayName === '日') continue; // 日曜休み

    const members = getShiftObjectsForDate(dateStr);
    candidates.push({
      dateStr,
      d: new Date(dateStr.replace(/-/g, '/')),
      dayName,
      count: members.length,
      isAlreadyIn: members.some(m => normName(m.name) === normName(currentMemberName)),
      isFull: members.length >= MAX_STAFF,
      isFixedDay: fixedDays.includes(dayName),
      isClosed: isClosedDay(dateStr)
    });
  }

  if (candidates.length === 0) {
    grid.innerHTML = '<div class="empty-state">振替可能な日程がありません</div>';
    return;
  }

  grid.innerHTML = candidates.map(c => {
    const disabled = c.isClosed || c.isAlreadyIn || c.isFull || c.isFixedDay;
    let statusText = '';
    let statusColor = 'var(--primary)';

    if (c.isClosed) {
      statusText = '練習なし';
      statusColor = 'var(--text-sub)';
    } else if (c.isFixedDay) {
      statusText = '固定曜日';
      statusColor = 'var(--text-sub)';
    } else if (c.isAlreadyIn) {
      statusText = '練習予定あり';
      statusColor = 'var(--text-sub)';
    } else if (c.isFull) {
      statusText = '満員 (14名)';
      statusColor = 'var(--danger)';
    } else {
      statusText = `〇 空きあり (${c.count}名)`;
    }

    return `
      <div class="target-date-card ${disabled ? 'disabled' : ''}" 
           id="target-card-${c.dateStr}" 
           onclick="${disabled ? '' : `selectQuickTargetDate('${c.dateStr}')`}">
        <div class="d-name">${c.d.getMonth() + 1}/${c.d.getDate()} (${c.dayName})</div>
        <div class="d-status" style="color: ${statusColor}; font-weight: 600;">${statusText}</div>
      </div>`;
  }).join('');
}

function selectQuickTargetDate(dateStr) {
  quickSelectedTargetDate = dateStr;
  document.getElementById('quick-selected-target-date').value = dateStr;

  document.querySelectorAll('.target-date-card').forEach(el => el.classList.remove('selected'));
  const card = document.getElementById(`target-card-${dateStr}`);
  if (card) card.classList.add('selected');

  const customInput = document.getElementById('quick-reschedule-custom-date');
  if (customInput) customInput.value = dateStr;
  updateQuickDateMessage();
}

function onQuickCustomDateSelect(val) {
  if (!val) return;
  quickSelectedTargetDate = val;
  document.getElementById('quick-selected-target-date').value = val;

  document.querySelectorAll('.target-date-card').forEach(el => el.classList.remove('selected'));
  const card = document.getElementById(`target-card-${val}`);
  if (card) card.classList.add('selected');
  updateQuickDateMessage();
}

// 選んだ日がルール違反なら赤文字で理由を表示（確定ボタンも押せなくする）
function updateQuickDateMessage() {
  const msgEl = document.getElementById('quick-date-error');
  const target = document.getElementById('quick-selected-target-date').value;
  const msg = getTransferDateMessage(target, quickBaseOrigin || quickSelectedOriginDate, currentMemberName, quickExtensionMode, quickSelectedOriginDate);
  if (msgEl) {
    msgEl.textContent = msg;
    msgEl.style.display = msg ? 'block' : 'none';
  }
  ['quick-reschedule-submit-btn', 'quick-ext-submit-btn'].forEach(id => {
    const b = document.getElementById(id);
    if (b) b.disabled = quickBlocked || !!msg;
  });
}

function setQuickExtensionMode(on) {
  quickExtensionMode = on;
  const show = (id, v) => { const el = document.getElementById(id); if (el) el.style.display = v ? '' : 'none'; };
  show('quick-ext-group', on);
  show('quick-ext-submit-btn', on);
  show('quick-reschedule-submit-btn', !on);
  show('quick-grid-group', !on); // 延長申請では期間外の日をカレンダーから選ぶ
  const toggle = document.getElementById('quick-ext-toggle');
  if (toggle) toggle.textContent = on ? '通常振替に戻る' : '振替日程延長';
  const reason = document.getElementById('quick-ext-reason');
  if (reason && !on) reason.value = '';
  updateQuickDateMessage();
}

function toggleQuickExtensionMode() {
  setQuickExtensionMode(!quickExtensionMode);
}

function submitQuickExtension() {
  const originDate = quickSelectedOriginDate;
  const targetDate = document.getElementById('quick-selected-target-date').value;
  const reason = document.getElementById('quick-ext-reason').value.trim();

  if (!currentMemberName) { alert('ログインしてください。'); return; }
  if (!targetDate || targetDate === originDate) { alert('振替希望日を選択してください。'); return; }
  // 振替し直しの延長申請も、最初の振替元を基準に判定する（申請の originalDate は今いる日）
  const base = quickBaseOrigin || originDate;
  const err = getTransferDateMessage(targetDate, base, currentMemberName, true, originDate);
  if (err) { alert(err); return; }
  if (!reason) { alert('延長が必要な理由を入力してください。'); return; }
  if (reason.length > 200) { alert('理由は200文字以内で入力してください。'); return; }

  const dayName = getDayName(base);
  if (!quickIsRetransfer && currentUserRole !== 'admin' && getRescheduleUsed(currentMemberName, dayName) >= maxReschedulePerDay) {
    alert(`${dayName}曜日枠の振替上限に達しています。`);
    return;
  }

  const reqObj = {
    id: Date.now(),
    name: currentMemberName,
    originalDate: originDate,
    type: 'extension_transfer',
    reason,
    targetDate,
    createdAt: new Date().toLocaleString('ja-JP')
  };
  setDoc(doc(db, 'requests', String(reqObj.id)), reqObj)
    .catch(() => alert('申請の送信に失敗しました。もう一度お試しください。'));
  closeModal('quick-reschedule-modal');
  alert('振替日程延長を申請しました。幹部・管理者の承認後に振替が確定します。');
}

async function confirmQuickReschedule() {
  const originDate = document.getElementById('quick-reschedule-origin-date').value;
  const targetDate = document.getElementById('quick-selected-target-date').value;

  if (!originDate) {
    alert('振替元の日付が不正です。');
    return;
  }
  if (!targetDate) {
    alert('振替希望日を選択してください。');
    return;
  }

  if (isSameDayLocked(originDate)) {
    alert(SAME_DAY_LOCK_MSG);
    return;
  }
  if (targetDate === originDate) {
    alert('別の日付を正しく選択してください。');
    return;
  }

  const originMembers = getShiftObjectsForDate(originDate);
  const item = originMembers.find(m => normName(m.name) === normName(currentMemberName));
  if (!item || !(item.type === 'fixed' || isRetransferItem(item))) {
    alert(`振替対象のシフトが見つかりませんでした。画面を再読み込みしてください。`);
    return;
  }
  // 振替済みの枠なら最初の振替元を基準にする（回数は消費しない）
  const retransfer = isRetransferItem(item);
  const base = getBaseOrigin(item, originDate);

  const err = getTransferDateMessage(targetDate, base, currentMemberName, false, originDate);
  if (err) {
    alert(err);
    return;
  }

  const dayName = getDayName(base);
  const used = getRescheduleUsed(currentMemberName, dayName);

  if (!retransfer && currentUserRole !== 'admin' && used >= maxReschedulePerDay) {
    alert(`${dayName}曜日枠の振替上限（${maxReschedulePerDay}回）に達しています。`);
    return;
  }

  if (currentUserRole !== 'admin' && originMembers.length - 1 < MIN_STAFF) {
    alert(`振替すると ${originDate} の参加者が ${originMembers.length - 1} 名となり、最低人数（${MIN_STAFF}名）を下回るため振替できません。\n事前に代理メンバーを立ててください。`);
    return;
  }

  // 振替実行
  removeMember(originDate, item);
  addMember(targetDate, { name: currentMemberName, originDate: base, type: retransfer ? item.type : 'transfer' });
  if (!retransfer) updateRescheduleCount(currentMemberName, dayName, 1);

  closeModal('quick-reschedule-modal');
  await saveStorage();

  const targetD = new Date(targetDate.replace(/-/g, '/'));
  const when = `${targetD.getMonth() + 1}月${targetD.getDate()}日 (${getDayName(targetDate)})`;
  alert(retransfer
    ? `${currentMemberName}さんを ${when} へ振替し直しました！\n（元の練習日: ${base}・振替回数は消費していません）`
    : `${currentMemberName}さんを ${when} へ振り替えました！\n（${dayName}曜枠 残り: ${Math.max(0, maxReschedulePerDay - (used + 1))}回）`);
}

function jumpToShiftDetail(dateStr) {
  switchView('shift-detail', dateStr);
}

function renderDashboard() {
  renderMyShift();
  renderTransferHistory();
  renderCalendar();
}

function render() {
  renderDashboard();
  renderTabs();
  renderContent();
}
render();

function selectDate(dateStr) {
  selectedDateStr = dateStr;
  render();
}

function changeWeek(direction) {
  currentMonday.setDate(currentMonday.getDate() + direction * 7);
  selectedDateStr = formatDate(getWeekDays(currentMonday)[0]);
  render();
}

// タイトルをタップ → カレンダーで選んだ日の週へ移動
function jumpToDate(dateStr) {
  if (!dateStr) return;
  const d = new Date(dateStr.replace(/-/g, '/'));
  if (Number.isNaN(d.getTime())) return;
  currentMonday = getMonday(d);
  // 日曜は活動日ではないので、その週の月曜を選択する
  selectedDateStr = d.getDay() === 0 ? formatDate(currentMonday) : dateStr;
  render();
}

const jumpInput = document.getElementById('jump-date');
jumpInput.addEventListener('change', e => jumpToDate(e.target.value));
jumpInput.addEventListener('click', () => {
  try { jumpInput.showPicker(); } catch (e) { /* 非対応ブラウザは標準動作に任せる */ }
});

/* ============ 共通バリデーション ============ */
// 振替先の日付チェック。問題があればメッセージを返す
/* ---- 練習なし（休業）の日 ----
   練習場の休業日などを幹部・管理者が設定する。練習なしの日は振替先・自由練習に選べない（admin も含む）。 */
function isClosedDay(dateStr) {
  return !!dateStr && Object.prototype.hasOwnProperty.call(closedDays, dateStr);
}

function closedReason(dateStr) {
  const r = closedDays[dateStr];
  return typeof r === 'string' ? r : '';
}

async function toggleClosedDay(dateStr = selectedDateStr) {
  if (!requireStaff()) return;
  const closing = !isClosedDay(dateStr);
  let reason = '';
  if (closing) {
    const input = prompt(`${dateStr} を「練習なし」にします。\n理由を入力してください（例：練習場休業）。空欄でも設定できます。`, '練習場休業');
    if (input === null) return; // キャンセル
    reason = input.trim().slice(0, 50);
  } else if (!(await askConfirm(`${dateStr} の「練習なし」を解除しますか？`))) {
    return;
  }
  const next = { ...closedDays };
  if (closing) next[dateStr] = reason;
  else delete next[dateStr];
  try {
    await setDoc(doc(db, 'config', 'closed'), { dates: next });
  } catch (e) {
    console.error('Closed day save failed:', e);
    alert('保存に失敗しました。もう一度お試しください。');
    return;
  }
  alert(closing
    ? `${dateStr} を「練習なし」にしました。\nこの日は振替先・自由練習に選べなくなります。`
    : `${dateStr} の「練習なし」を解除しました。`);
}

function validateTargetDate(targetDate, originDate, name) {
  if (!targetDate || targetDate === originDate) return '別の日付を正しく選択してください。';
  if (!/^\d{4}-\d{2}-\d{2}$/.test(targetDate)) return '日付の形式が正しくありません。';
  if (Number.isNaN(new Date(targetDate.replace(/-/g, '/')).getTime())) return '日付が正しくありません。';
  if (!OPEN_DAYS.includes(getDayName(targetDate))) return '日曜日は活動日ではないため振替できません。';
  if (isClosedDay(targetDate)) return `${targetDate} は練習なし（休業）のため振替できません。`;
  if (targetDate < formatDate(new Date())) return '過去の日付には振替できません。';
  const members = getShiftObjectsForDate(targetDate);
  if (members.length >= MAX_STAFF) return `${targetDate} は最大人数の${MAX_STAFF}名に達しているため振替できません。`;
  if (members.some(m => m.name === name)) return `${name}さんは既に ${targetDate} に登録されています。`;
  return '';
}

/* ---- 振替可能日程ルール ----
   ・振替元の前後 TRANSFER_WINDOW_DAYS 日以内（例: 10/21 → 10/15〜10/27）
   ・自分の固定曜日以外の日
   上記を満たせば自動確定。期間を超える日は「振替日程延長申請」で幹部/adminの承認が必要。 */
const TRANSFER_WINDOW_DAYS = 6;

function addDays(dateStr, n) {
  const d = new Date(dateStr.replace(/-/g, '/'));
  d.setDate(d.getDate() + n);
  return formatDate(d);
}

function getTransferWindow(originDate) {
  return { min: addDays(originDate, -TRANSFER_WINDOW_DAYS), max: addDays(originDate, TRANSFER_WINDOW_DAYS) };
}

function isWithinTransferWindow(targetDate, originDate) {
  const w = getTransferWindow(originDate);
  return targetDate >= w.min && targetDate <= w.max;
}

function getFixedDays(name) {
  const n = normName(name);
  return OPEN_DAYS.filter(d => (masterConfig[d] || []).some(m => normName(m) === n));
}

// 自分の固定曜日への振替ならメッセージを返す
function checkNotFixedDay(targetDate, name) {
  const days = getFixedDays(name);
  if (days.includes(getDayName(targetDate))) {
    return `振替できません。曜日を確認してください。\n（${name}さんの固定曜日: ${days.join('・')}）`;
  }
  return '';
}

/* ---- 当日ロック ----
   当日（以前）の枠からの振替は不可（admin除く）。当日への振替と特例申請は可。振替取消は getCancelBlockMsg を参照。 */
const SAME_DAY_LOCK_MSG = '当日の振替・振替取消はできません。\n必要な場合は「特例申請」を行ってください。';

function isSameDayLocked(...dates) {
  if (currentUserRole === 'admin') return false;
  const today = formatDate(new Date());
  return dates.some(d => d && d <= today);
}

// 振替取消（振替先 → 振替元へ戻す）ができない理由を返す（できるなら ''）。
// 振替先が当日以前・振替元が過去なら不可。振替元が当日なら、その日の人数が上限未満のときだけ可（admin除く）
function getCancelBlockMsg(originDate, targetDate) {
  if (currentUserRole === 'admin') return '';
  const today = formatDate(new Date());
  if ((targetDate && targetDate <= today) || (originDate && originDate < today)) return SAME_DAY_LOCK_MSG;
  if (originDate === today && getShiftObjectsForDate(originDate).length >= MAX_STAFF) {
    return `振替元の ${originDate}（当日）は人数が上限（${MAX_STAFF}名）に達しているため、振替取消できません。`;
  }
  return '';
}

/* ---- 振替受付開始・受付時間 ----
   通常振替は振替元の日の TRANSFER_OPEN_DAYS 日前 TRANSFER_OPEN_HOUR:00 から可能。
   また毎日 TRANSFER_OPEN_HOUR:00〜TRANSFER_CLOSE_HOUR:00 の間のみ可能（いずれも admin除く）。
   振替日程延長申請・特例申請・振替取消は時間外でも可。 */
const TRANSFER_OPEN_DAYS = 14;
const TRANSFER_OPEN_HOUR = 8;
const TRANSFER_CLOSE_HOUR = 20;

function getTransferOpenTime(originDate) {
  const d = new Date(originDate.replace(/-/g, '/'));
  d.setDate(d.getDate() - TRANSFER_OPEN_DAYS);
  d.setHours(TRANSFER_OPEN_HOUR, 0, 0, 0);
  return d;
}

// 受付開始前・受付時間外ならメッセージを返す
function getTransferNotOpenMsg(originDate) {
  if (currentUserRole === 'admin' || !originDate) return '';
  const now = new Date();
  const open = getTransferOpenTime(originDate);
  if (now < open) {
    return `この日の振替受付は ${open.getMonth() + 1}月${open.getDate()}日 ${TRANSFER_OPEN_HOUR}:00 からです。`;
  }
  const hour = now.getHours();
  if (hour < TRANSFER_OPEN_HOUR || hour >= TRANSFER_CLOSE_HOUR) {
    return `振替の受付時間は毎日 ${TRANSFER_OPEN_HOUR}:00〜${TRANSFER_CLOSE_HOUR}:00 です。`;
  }
  return '';
}

function setMinDate(inputId) {
  document.getElementById(inputId).min = formatDate(new Date());
}

/* ============ 自由練習 ============ */
// 追加ボタンを押したアカウントの名前で登録する
async function addFreeShift() {
  const members = getShiftObjectsForDate(selectedDateStr);
  if (members.length >= MAX_STAFF) return;

  if (isClosedDay(selectedDateStr)) {
    alert(`${selectedDateStr} は練習なし（休業）のため、自由練習を追加できません。`);
    return;
  }

  const name = normName(currentMemberName);
  if (!name) { alert('ログインしてください。'); return; }
  if (members.some(m => normName(m.name) === name)) {
    alert(`${name}さんは既に ${selectedDateStr} に登録されています。`);
    return;
  }
  if (!(await askConfirm(`${name}さんを ${selectedDateStr} の自由練習に追加しますか？`))) return;
  addMember(selectedDateStr, { name, originDate: selectedDateStr, type: 'free' });
  saveStorage();
}

async function removeFreeShift(item) {
  if (!canOperateOn(item.name)) {
    alert('ご自身のシフトのみ削除できます。');
    return;
  }
  if (await askConfirm(`${item.name}さんの自由練習を削除しますか？`)) {
    removeMember(selectedDateStr, item);
    saveStorage();
  }
}

/* ============ 特例申請 ============ */
function openSpecialRequestModal(name, index) {
  if (!canOperateOn(name)) {
    alert('ご自身のシフトのみ申請できます。');
    return;
  }
  document.getElementById('special-req-title').textContent = `【特例申請】${name}さん (${selectedDateStr})`;
  document.getElementById('req-member-name').value = name;
  document.getElementById('req-member-index').value = index;
  document.getElementById('req-type').value = 'absent';
  document.getElementById('req-reason').value = '';
  document.getElementById('req-target-date').value = selectedDateStr;
  setMinDate('req-target-date');
  clearReqPhoto();
  toggleReqTypeUI();
  document.getElementById('special-request-modal').style.display = 'flex';
}

function toggleReqTypeUI() {
  const type = document.getElementById('req-type').value;
  document.getElementById('group-target-date').style.display = type === 'special_transfer' ? 'block' : 'none';
}

function submitSpecialRequest() {
  const name = document.getElementById('req-member-name').value;
  const type = document.getElementById('req-type').value;
  const reason = document.getElementById('req-reason').value.trim();
  const targetDate = document.getElementById('req-target-date').value;

  if (!reason) { alert('理由を入力してください。'); return; }
  if (reason.length > 200) { alert('理由は200文字以内で入力してください。'); return; }

  if (type === 'special_transfer') {
    const err = validateTargetDate(targetDate, selectedDateStr, name);
    if (err) { alert(err); return; }
  }

  if (pendingRequests.some(r => r.name === name && r.originalDate === selectedDateStr)) {
    alert('この日の申請は既に送信済みです。管理者の対応をお待ちください。');
    return;
  }

  const reqObj = {
    id: Date.now(),
    name,
    originalDate: selectedDateStr,
    type,
    reason,
    targetDate: type === 'special_transfer' ? targetDate : '',
    createdAt: new Date().toLocaleString('ja-JP')
  };
  // 写真は申請本体とは別ドキュメント（requestPhotos/{id}）に保存し、申請と同時に書き込む
  const photo = reqPhotoDataUrl;
  if (photo) reqObj.hasPhoto = true;
  const batch = writeBatch(db);
  batch.set(doc(db, 'requests', String(reqObj.id)), reqObj);
  if (photo) batch.set(doc(db, 'requestPhotos', String(reqObj.id)), { data: photo });
  batch.commit()
    .catch(err => {
      console.error('Special request failed:', err);
      alert(`申請の送信に失敗しました。もう一度お試しください。\n（${err && err.code ? err.code : 'unknown'}）`);
    });
  closeModal('special-request-modal');
  clearReqPhoto();
  alert('管理者に申請を送信しました。承認されるまでしばらくお待ちください。');
}

/* ---- 特例申請の写真添付 ----
   Firestore の1ドキュメント上限（1MiB）に収まるよう、端末側で縮小・JPEG圧縮して data URL で保存する */
const REQ_PHOTO_MAX_SIDE = 1280;
const REQ_PHOTO_MAX_CHARS = 700000;
let reqPhotoDataUrl = '';

function clearReqPhoto() {
  reqPhotoDataUrl = '';
  const input = document.getElementById('req-photo');
  if (input) input.value = '';
  const preview = document.getElementById('req-photo-preview');
  if (preview) preview.style.display = 'none';
  const img = document.getElementById('req-photo-img');
  if (img) img.removeAttribute('src');
}

function loadImageFromFile(file) {
  return new Promise((resolve, reject) => {
    const url = URL.createObjectURL(file);
    const img = new Image();
    img.onload = () => { URL.revokeObjectURL(url); resolve(img); };
    img.onerror = () => { URL.revokeObjectURL(url); reject(new Error('image decode failed')); };
    img.src = url;
  });
}

async function compressPhoto(file) {
  const img = await loadImageFromFile(file);
  let side = REQ_PHOTO_MAX_SIDE;
  for (let attempt = 0; attempt < 6; attempt++) {
    const scale = Math.min(1, side / Math.max(img.naturalWidth, img.naturalHeight));
    const canvas = document.createElement('canvas');
    canvas.width = Math.max(1, Math.round(img.naturalWidth * scale));
    canvas.height = Math.max(1, Math.round(img.naturalHeight * scale));
    const ctx = canvas.getContext('2d');
    ctx.fillStyle = '#fff'; // 透過PNGの背景を白に
    ctx.fillRect(0, 0, canvas.width, canvas.height);
    ctx.drawImage(img, 0, 0, canvas.width, canvas.height);
    const dataUrl = canvas.toDataURL('image/jpeg', attempt < 3 ? 0.75 : 0.6);
    if (dataUrl.length <= REQ_PHOTO_MAX_CHARS) return dataUrl;
    side = Math.round(side * 0.75);
  }
  throw new Error('photo too large');
}

async function onReqPhotoSelected(input) {
  const file = input.files && input.files[0];
  if (!file) { clearReqPhoto(); return; }
  if (!file.type.startsWith('image/')) {
    alert('画像ファイルを選択してください。');
    clearReqPhoto();
    return;
  }
  try {
    reqPhotoDataUrl = await compressPhoto(file);
    document.getElementById('req-photo-img').src = reqPhotoDataUrl;
    document.getElementById('req-photo-preview').style.display = 'flex';
  } catch (e) {
    console.warn('Photo processing failed:', e);
    alert('この画像は読み込めませんでした。別の写真（JPEG・PNG）を選んでください。');
    clearReqPhoto();
  }
}

// 申請一覧から添付写真を表示（admin / 幹部）
async function showRequestPhoto(reqId) {
  if (!requireStaff()) return;
  let data = '';
  try {
    const snap = await getDoc(doc(db, 'requestPhotos', String(reqId)));
    data = snap.exists() && typeof snap.data().data === 'string' ? snap.data().data : '';
  } catch (e) {
    console.warn('Photo load failed:', e);
  }
  openPhotoViewer(data, '添付写真');
}

// 写真を大きく表示する（data は data:image/... の文字列）
function openPhotoViewer(data, title) {
  if (typeof data !== 'string' || !data.startsWith('data:image/')) {
    alert('写真を読み込めませんでした。');
    return;
  }
  const wrap = document.createElement('div');
  wrap.className = 'modal';
  wrap.style.display = 'flex';
  wrap.style.zIndex = '10000';
  wrap.innerHTML = `
    <div class="modal-content photo-viewer">
      <div class="modal-title"></div>
      <img alt="">
      <div class="modal-actions">
        <button class="btn-action" data-close>閉じる</button>
      </div>
    </div>`;
  wrap.querySelector('.modal-title').textContent = title;
  wrap.querySelector('img').alt = title;
  wrap.querySelector('img').src = data;
  wrap.addEventListener('click', e => {
    if (e.target === wrap || e.target.closest('[data-close]')) wrap.remove();
  });
  document.body.appendChild(wrap);
}

/* ============ 申請管理（管理者） ============ */
function openRequestsModal() {
  document.getElementById('dropdown-menu').classList.remove('show');
  if (!requireStaff()) return;

  const listDiv = document.getElementById('requests-list');
  if (pendingRequests.length === 0) {
    listDiv.innerHTML = '<p style="font-size:13px; color:var(--text-sub); text-align:center; padding: 20px 0;">届いている特例申請はありません。</p>';
  } else {
    listDiv.innerHTML = pendingRequests.map(req => {
      const isAbsent = req.type === 'absent';
      const badge = isAbsent
        ? '<span class="request-type-badge req-absent">特例欠席</span>'
        : req.type === 'extension_transfer'
          ? '<span class="request-type-badge req-special">振替日程延長</span>'
          : '<span class="request-type-badge req-special">特別振替 (回数なし)</span>';
      const id = Number(req.id);
      return `
        <div class="request-card">
          <div>${badge} <strong style="font-size:14px;">${esc(req.name)}</strong></div>
          <div style="font-size:11px; color:var(--text-sub); margin-top:2px;">
            対象日: ${esc(req.originalDate)}${isAbsent ? '' : ` ➔ 振替希望: ${esc(req.targetDate)}`}${requestRetransferNote(req)}
          </div>
          <div class="request-reason">理由: ${esc(req.reason)}</div>
          ${req.hasPhoto ? `<button type="button" class="btn-action" style="font-size:11px; margin-bottom:6px;" data-req-photo data-id="${id}">📷 添付写真を見る</button>` : ''}
          <div style="font-size:10px; color:#999; margin-bottom:8px;">申請日時: ${esc(req.createdAt)}</div>
          <div style="display:flex; gap:6px; justify-content:flex-end;">
            <button class="btn-action btn-cancel" data-req-action="reject" data-id="${id}">却下</button>
            <button class="btn-main" style="padding: 6px 12px; font-size:12px; flex:initial;" data-req-action="approve" data-id="${id}">承認して実行</button>
          </div>
        </div>`;
    }).join('');
  }
  document.getElementById('requests-modal').style.display = 'flex';
}

// 申請一覧モーダルが開いているときだけ再描画（履歴パネルから操作した場合は開かない）
function refreshRequestsView() {
  const m = document.getElementById('requests-modal');
  if (m && m.style.display === 'flex') openRequestsModal();
}

function approveRequest(reqId) {
  if (!requireStaff()) return;
  const reqIndex = pendingRequests.findIndex(r => r.id === reqId);
  if (reqIndex === -1) return;
  const req = pendingRequests[reqIndex];

  const origin = getShiftObjectsForDate(req.originalDate);
  const item = origin.find(m => m.name === req.name);

  if (!item) {
    alert(`${req.name}さんは ${req.originalDate} のシフトに存在しないため、この申請は処理できません。申請を削除します。`);
    dirty.reqs.add(req.id);
    pendingRequests.splice(reqIndex, 1);
    saveStorage();
    refreshRequestsView();
    return;
  }

  // 振替済みの枠への申請なら、最初の振替元を引き継ぐ（振替回数は「transfer の枠」だけが消費している状態を保つ）
  const retransfer = isRetransferItem(item);
  const base = getBaseOrigin(item, req.originalDate);

  if (req.type === 'absent') {
    removeMember(req.originalDate, item);
    alert(`${req.name}さんの ${req.originalDate} の特例欠席を承認し、シフトから外しました。`);
  } else if (req.type === 'special_transfer') {
    const err = req.targetDate === req.originalDate
      ? '別の日付を正しく選択してください。'
      : validateTargetDate(req.targetDate, base, req.name);
    if (err) { alert(`特別振替を実行できません：\n${err}`); return; }

    removeMember(req.originalDate, item);
    addMember(req.targetDate, { name: req.name, originDate: base, type: 'special_transfer' });
    // 通常振替の枠を特別振替にした場合は、消費していた1回を戻す
    if (item.type === 'transfer') updateRescheduleCount(req.name, getDayName(base), -1);
    alert(`${req.name}さんの特別振替（${req.originalDate} ➔ ${req.targetDate}）を承認しました。※振替回数は消費されません。`);
  } else if (req.type === 'extension_transfer') {
    const err = req.targetDate === req.originalDate
      ? '別の日付を正しく選択してください。'
      : validateTargetDate(req.targetDate, base, req.name) || checkNotFixedDay(req.targetDate, req.name);
    if (err) { alert(`振替日程延長を実行できません：\n${err}`); return; }

    // 振替として確定（新規の振替なら回数を消費。振替し直しなら枠の種類と元の日を引き継ぎ、回数は消費しない）
    removeMember(req.originalDate, item);
    addMember(req.targetDate, { name: req.name, originDate: base, type: retransfer ? item.type : 'transfer' });
    if (!retransfer) updateRescheduleCount(req.name, getDayName(base), 1);
    alert(retransfer
      ? `${req.name}さんの振替日程延長（${req.originalDate} ➔ ${req.targetDate}、元の練習日 ${base}）を承認し、振替し直しを確定しました。`
      : `${req.name}さんの振替日程延長（${req.originalDate} ➔ ${req.targetDate}）を承認し、振替を確定しました。`);
  } else {
    return;
  }

  dirty.reqs.add(req.id);
  pendingRequests.splice(reqIndex, 1);
  saveStorage();
  refreshRequestsView();
}

function rejectRequest(reqId) {
  if (!requireStaff()) return;
  if (confirm('この申請を却下しますか？')) {
    dirty.reqs.add(reqId);
    pendingRequests = pendingRequests.filter(r => r.id !== reqId);
    saveStorage();
    refreshRequestsView();
  }
}

/* ============ 通常振替 ============ */
let rescheduleBaseOrigin = ''; // 通常振替モーダルの基準日（振替し直しなら最初の振替元）

function openRescheduleModal(name, index) {
  if (!canOperateOn(name)) {
    alert('ご自身のシフトのみ振替できます。');
    return;
  }
  if (isSameDayLocked(selectedDateStr)) {
    alert(SAME_DAY_LOCK_MSG);
    return;
  }
  const item = getShiftObjectsForDate(selectedDateStr)[index];
  const retransfer = isRetransferItem(item);
  const base = getBaseOrigin(item, selectedDateStr);
  const dayName = getDayName(base);
  if (!retransfer && currentUserRole !== 'admin' && getRescheduleUsed(name, dayName) >= maxReschedulePerDay) {
    alert(`${name}さんの【${dayName}曜日枠】の振替上限（${maxReschedulePerDay}回）に達しています。\n上限を超える場合は「特例申請」ボタンから管理者に申請してください。`);
    return;
  }
  if (currentUserRole !== 'admin' && getShiftObjectsForDate(selectedDateStr).length - 1 < MIN_STAFF) {
    alert(`振替すると ${selectedDateStr} が${MIN_STAFF}名未満になります。\n代理を立ててください。`);
    return;
  }
  rescheduleBaseOrigin = base;
  document.getElementById('reschedule-modal-title').textContent = retransfer
    ? `【振替し直し】${name}さん（元の練習日: ${base}）`
    : `【通常振替】${name}さん`;
  document.getElementById('reschedule-member-name').value = name;
  document.getElementById('reschedule-member-index').value = index;
  document.getElementById('reschedule-date-input').value = selectedDateStr;
  setMinDate('reschedule-date-input');
  setExtensionMode(false);
  const w = getTransferWindow(base);
  const hint = document.getElementById('reschedule-range-hint');
  const notOpen = getTransferNotOpenMsg(base);
  if (hint) hint.innerHTML = `振替可能期間: ${esc(w.min)} 〜 ${esc(w.max)}（ご自身の固定曜日を除く）`
    + (retransfer ? `<br>※振替し直しは元の練習日（${esc(base)}）が基準です。振替回数は消費しません。` : '')
    + (notOpen ? `<br><span style="color:var(--danger);">※${esc(notOpen)}（振替日程延長の申請は可能）</span>` : '');
  updateRescheduleDateMessage();
  document.getElementById('reschedule-modal').style.display = 'flex';
}

function executeReschedule() {
  const name = document.getElementById('reschedule-member-name').value;
  const index = parseInt(document.getElementById('reschedule-member-index').value, 10);
  const targetDate = document.getElementById('reschedule-date-input').value;

  if (!canOperateOn(name)) {
    alert('ご自身のシフトのみ振替できます。');
    closeModal('reschedule-modal');
    return;
  }

  const members = getShiftObjectsForDate(selectedDateStr);
  const item = members[index];
  if (!item || item.name !== name || !(item.type === 'fixed' || isRetransferItem(item))) {
    alert('対象のメンバー情報が変わっています。画面を確認してやり直してください。');
    closeModal('reschedule-modal');
    return;
  }
  const retransfer = isRetransferItem(item);
  const base = getBaseOrigin(item, selectedDateStr);

  if (isSameDayLocked(selectedDateStr)) { alert(SAME_DAY_LOCK_MSG); return; }
  if (!targetDate || targetDate === selectedDateStr) { alert('別の日付を正しく選択してください。'); return; }

  const err = getTransferDateMessage(targetDate, base, name, false, selectedDateStr);
  if (err) { alert(err); return; }

  const dayName = getDayName(base);
  const used = getRescheduleUsed(name, dayName);
  if (!retransfer && currentUserRole !== 'admin' && used >= maxReschedulePerDay) {
    alert(`${dayName}曜日枠の振替上限に達しています。`);
    return;
  }

  if (currentUserRole !== 'admin' && members.length - 1 < MIN_STAFF) {
    alert(`振替すると ${selectedDateStr} が${MIN_STAFF}名未満になります。\n代理を立ててください。`);
    closeModal('reschedule-modal');
    return;
  }

  removeMember(selectedDateStr, item);
  addMember(targetDate, { name, originDate: base, type: retransfer ? item.type : 'transfer' });
  if (!retransfer) updateRescheduleCount(name, dayName, 1);

  closeModal('reschedule-modal');
  saveStorage();
  alert(retransfer
    ? `${name}さんを ${targetDate} へ振替し直しました。\n（元の練習日: ${base}・振替回数は消費していません）`
    : `${name}さんを ${targetDate} へ振替しました。\n（${dayName}曜枠 振替残り: ${Math.max(0, maxReschedulePerDay - (used + 1))}回）`);
}

/* ---- 振替し直し ----
   振替済みの枠（transfer / special_transfer）も、もう一度振り替えられる。
   その場合、振替可能期間・受付開始・延長申請は「最初の振替元の日付」（item.originDate）を基準にし、
   振替回数は消費しない（同じ1回分の振替の行き先を変えるだけ）。 */
function isRetransferItem(item) {
  return !!item && (item.type === 'transfer' || item.type === 'special_transfer') && !!item.originDate;
}

// 振替の基準になる日付（通常はその日、振替済みの枠なら最初の振替元）
function getBaseOrigin(item, date) {
  return isRetransferItem(item) ? item.originDate : date;
}

// 申請の対象が振替済みの枠なら「（振替し直し・元の練習日 …）」を返す（申請一覧の表示用、HTMLエスケープ済み）
function requestRetransferNote(req) {
  if (req.type === 'absent') return '';
  const item = getShiftObjectsForDate(req.originalDate).find(m => m.name === req.name);
  return isRetransferItem(item) ? `（振替し直し・元の練習日 ${esc(item.originDate)}）` : '';
}

// 振替先の日付がルール違反なら理由を返す（通常振替/延長申請の両モーダルで共通）
// origin: 基準日（最初の振替元）、from: 今その人がいる日（振替し直しのときだけ origin と異なる）
function getTransferDateMessage(target, origin, name, extension, from = origin) {
  if (!target || target === from) return '';
  if (target === origin) return `元の練習日（${origin}）に戻す場合は「振替取消」を使ってください。`;
  if (!extension) {
    const notOpen = getTransferNotOpenMsg(origin);
    if (notOpen) return notOpen;
  }
  const msg = validateTargetDate(target, origin, name) || checkNotFixedDay(target, name);
  if (msg) return msg;
  const inWindow = isWithinTransferWindow(target, origin);
  if (!extension && !inWindow) return '振替可能期間外です。期間内の日程を選ぶか、「振替日程延長」から申請してください。';
  if (extension && inWindow) return '振替可能期間内の日程です。「通常振替に戻る」から振替してください。';
  return '';
}

// 日付を選んだ時点で、ルール違反なら赤文字で理由を表示（OKボタンも押せなくする）
function updateRescheduleDateMessage() {
  const msgEl = document.getElementById('reschedule-date-error');
  if (!msgEl) return;
  const modal = document.getElementById('reschedule-modal');
  const extension = !!(modal && modal.dataset.extension === '1');
  const name = document.getElementById('reschedule-member-name').value;
  const target = document.getElementById('reschedule-date-input').value;

  const msg = getTransferDateMessage(target, rescheduleBaseOrigin || selectedDateStr, name, extension, selectedDateStr);
  msgEl.textContent = msg;
  msgEl.style.display = msg ? 'block' : 'none';
  ['reschedule-confirm', 'reschedule-ext-submit'].forEach(id => {
    const b = document.getElementById(id);
    if (b) b.disabled = !!msg;
  });
}

const rescheduleDateInput = document.getElementById('reschedule-date-input');
if (rescheduleDateInput) {
  rescheduleDateInput.addEventListener('input', updateRescheduleDateMessage);
  rescheduleDateInput.addEventListener('change', updateRescheduleDateMessage);
}

/* ---- 振替日程延長申請（振替可能期間外への振替。幹部/adminの承認で確定） ---- */
function setExtensionMode(on) {
  const show = (id, v) => { const el = document.getElementById(id); if (el) el.style.display = v ? '' : 'none'; };
  show('reschedule-ext-group', on);
  show('reschedule-ext-submit', on);
  show('reschedule-confirm', !on);
  const toggle = document.getElementById('reschedule-ext-toggle');
  if (toggle) toggle.textContent = on ? '通常振替に戻る' : '振替日程延長';
  const reason = document.getElementById('reschedule-ext-reason');
  if (reason && !on) reason.value = '';
  const modal = document.getElementById('reschedule-modal');
  if (modal) modal.dataset.extension = on ? '1' : '';
  updateRescheduleDateMessage();
}

function toggleExtensionMode() {
  const modal = document.getElementById('reschedule-modal');
  setExtensionMode(!(modal && modal.dataset.extension === '1'));
}

function submitExtensionRequest() {
  const name = document.getElementById('reschedule-member-name').value;
  const index = parseInt(document.getElementById('reschedule-member-index').value, 10);
  const targetDate = document.getElementById('reschedule-date-input').value;
  const reason = document.getElementById('reschedule-ext-reason').value.trim();

  if (!canOperateOn(name)) {
    alert('ご自身のシフトのみ申請できます。');
    closeModal('reschedule-modal');
    return;
  }
  const item = getShiftObjectsForDate(selectedDateStr)[index];
  if (!item || item.name !== name || !(item.type === 'fixed' || isRetransferItem(item))) {
    alert('対象のメンバー情報が変わっています。画面を確認してやり直してください。');
    closeModal('reschedule-modal');
    return;
  }
  // 振替し直しの延長申請も、最初の振替元を基準に判定する（申請の originalDate は今いる日）
  const retransfer = isRetransferItem(item);
  const base = getBaseOrigin(item, selectedDateStr);

  if (!targetDate || targetDate === selectedDateStr) { alert('別の日付を正しく選択してください。'); return; }
  const err = getTransferDateMessage(targetDate, base, name, true, selectedDateStr);
  if (err) { alert(err); return; }
  if (!reason) { alert('延長が必要な理由を入力してください。'); return; }
  if (reason.length > 200) { alert('理由は200文字以内で入力してください。'); return; }

  const dayName = getDayName(base);
  if (!retransfer && currentUserRole !== 'admin' && getRescheduleUsed(name, dayName) >= maxReschedulePerDay) {
    alert(`${dayName}曜日枠の振替上限に達しています。`);
    return;
  }

  const reqObj = {
    id: Date.now(),
    name,
    originalDate: selectedDateStr,
    type: 'extension_transfer',
    reason,
    targetDate,
    createdAt: new Date().toLocaleString('ja-JP')
  };
  setDoc(doc(db, 'requests', String(reqObj.id)), reqObj)
    .catch(() => alert('申請の送信に失敗しました。もう一度お試しください。'));
  closeModal('reschedule-modal');
  alert('振替日程延長を申請しました。幹部・管理者の承認後に振替が確定します。');
}

async function cancelReschedule(item, targetDate = selectedDateStr) {
  if (!canOperateOn(item.name)) {
    alert('ご自身の振替のみ取り消せます。');
    return;
  }
  const cancelBlock = getCancelBlockMsg(item.originDate, targetDate);
  if (cancelBlock) {
    alert(cancelBlock);
    return;
  }
  if (!(await askConfirm(`${item.name}さんの振替を取り消し、元に戻しますか？`))) return;

  // 旧データ等で元の日付が無い場合は、元の枠に戻せないので振替枠の削除のみ行う
  const originDate = item.originDate;

  removeMember(targetDate, item);

  if (!originDate) {
    saveStorage();
    alert(`${item.name}さんの振替枠を削除しました。\n（元の日付が記録されていないため、元の枠への復元はできません）`);
    return;
  }

  // 元の日に既にいる場合は二重登録しない
  if (!hasMember(originDate, item.name)) {
    addMember(originDate, { name: item.name, originDate, type: 'fixed' });
  }
  if (item.type !== 'special_transfer') {
    updateRescheduleCount(item.name, getDayName(originDate), -1);
  }

  saveStorage();
  alert(`${item.name}さんの振替を取り消し、${originDate} の枠に戻しました。`);
}



/* ============ データ管理 ============ */
/* ============ 練習ノート（日ごとの練習内容の共有） ============
   practiceLogs/{日付}_{uid} = 1人1日1件の記録（全員が閲覧、本人のみ作成・編集）
     shot / short / training: 箇条書きの各行、balls: 球数、score: スコア、hasPhoto、likes: いいねした uid、commentCount
   practiceLogs/{id}/comments/{自動ID} = コメント
   practicePhotos/{id} = 添付写真（data URL。特例申請と同じく端末で縮小して保存） */
const PRACTICE_SECTIONS = [
  { key: 'shot', label: 'ショット', cls: 'pc-shot' },
  { key: 'short', label: 'ショートゲーム', cls: 'pc-short' },
  { key: 'training', label: 'トレーニング', cls: 'pc-training' }
];
const PRACTICE_MAX_ITEMS = 30;
const PRACTICE_MAX_ITEM_CHARS = 100;

let practiceMonth = (() => { const d = new Date(); return new Date(d.getFullYear(), d.getMonth(), 1); })();
let practiceSelectedDate = formatDate(new Date());
let practiceLogs = {};        // id -> 記録（表示中の月の分）
let practiceUnsub = null;
let practiceCommentsUnsub = null;
let practiceCommentsPostId = '';
let practicePhotoDataUrl = '';  // 編集中に選んだ新しい写真
let practiceRemovePhoto = false;

function myUid() {
  return auth.currentUser ? auth.currentUser.uid : '';
}

function practiceIdFor(date, uid) {
  return `${date}_${uid}`;
}

function startPracticeListener() {
  if (practiceUnsub) { practiceUnsub(); practiceUnsub = null; }
  if (!auth.currentUser) return;
  const start = formatDate(practiceMonth);
  const end = formatDate(new Date(practiceMonth.getFullYear(), practiceMonth.getMonth() + 1, 0));
  const q = query(collection(db, 'practiceLogs'), where('date', '>=', start), where('date', '<=', end));
  practiceUnsub = onSnapshot(q, snap => {
    practiceLogs = {};
    snap.forEach(d => { practiceLogs[d.id] = { id: d.id, ...d.data() }; });
    renderPractice();
  }, e => {
    console.warn('Practice logs listen failed:', e);
    renderPractice();
  });
  renderPractice();
}

function stopPracticeListeners() {
  if (practiceUnsub) { practiceUnsub(); practiceUnsub = null; }
  if (practiceCommentsUnsub) { practiceCommentsUnsub(); practiceCommentsUnsub = null; }
  practiceLogs = {};
}

function changePracticeMonth(delta) {
  practiceMonth = new Date(practiceMonth.getFullYear(), practiceMonth.getMonth() + delta, 1);
  startPracticeListener();
}

function selectPracticeDate(dateStr) {
  practiceSelectedDate = dateStr;
  renderPractice();
}

function practiceLogsOn(dateStr) {
  return Object.values(practiceLogs)
    .filter(p => p.date === dateStr)
    .sort((a, b) => (a.createdAt || 0) - (b.createdAt || 0));
}

function renderPractice() {
  const title = document.getElementById('practice-month-title');
  const grid = document.getElementById('practice-calendar-grid');
  if (!title || !grid) return;
  const y = practiceMonth.getFullYear();
  const m = practiceMonth.getMonth();
  title.textContent = `${y}年${m + 1}月`;

  const today = formatDate(new Date());
  const uid = myUid();
  const firstDow = new Date(y, m, 1).getDay();
  const days = new Date(y, m + 1, 0).getDate();
  let html = '';
  for (let i = 0; i < firstDow; i++) html += '<div class="cal-cell other-month"></div>';
  for (let d = 1; d <= days; d++) {
    const dateStr = formatDate(new Date(y, m, d));
    const dow = new Date(y, m, d).getDay();
    const logs = practiceLogsOn(dateStr);
    const mine = logs.some(p => p.uid === uid);
    const cls = ['cal-cell', 'practice-cell'];
    if (dow === 0) cls.push('is-sunday-text');
    if (dow === 6) cls.push('is-saturday');
    if (dateStr === today) cls.push('is-today');
    if (dateStr === practiceSelectedDate) cls.push('is-selected');
    html += `
      <div class="${cls.join(' ')}" data-practice-date="${dateStr}">
        <span class="cal-date-num">${d}</span>
        ${logs.length ? `<span class="cal-badge count-ok">${logs.length}件</span>` : '<span class="cal-badge-empty"></span>'}
        ${mine ? '<span class="practice-mine-dot" title="自分の記録あり"></span>' : ''}
      </div>`;
  }
  grid.innerHTML = html;

  // 選択日の一覧
  const sel = new Date(practiceSelectedDate.replace(/-/g, '/'));
  const dayTitle = document.getElementById('practice-day-title');
  if (dayTitle) dayTitle.textContent = `${sel.getMonth() + 1}月${sel.getDate()}日（${WEEKDAYS[sel.getDay()]}）の練習`;
  const writeBtn = document.getElementById('practice-write-btn');
  const myLog = practiceLogs[practiceIdFor(practiceSelectedDate, uid)];
  if (writeBtn) writeBtn.textContent = myLog ? '自分の記録を編集' : '＋ 記録する';

  const list = document.getElementById('practice-day-list');
  if (!list) return;
  const logs = practiceLogsOn(practiceSelectedDate);
  list.innerHTML = logs.length
    ? logs.map(practiceCardHtml).join('')
    : '<div class="empty-state">まだ記録がありません。「＋ 記録する」から今日の練習を書いてみましょう。</div>';
}

function practiceCardHtml(p) {
  const uid = myUid();
  const isMine = p.uid === uid;
  const likes = Array.isArray(p.likes) ? p.likes : [];
  const liked = likes.includes(uid);
  const sections = PRACTICE_SECTIONS.map(s => {
    const items = Array.isArray(p[s.key]) ? p[s.key] : [];
    if (!items.length) return '';
    return `
      <div class="pc-section">
        <div class="pc-label ${s.cls}">${s.label}</div>
        <ul class="pc-list">${items.map(t => `<li>${esc(t)}</li>`).join('')}</ul>
      </div>`;
  }).join('');
  const stats = [
    Number.isInteger(p.balls) ? `<span class="pc-stat">球数 <strong>${p.balls}</strong>球</span>` : '',
    Number.isInteger(p.score) ? `<span class="pc-stat">スコア <strong>${p.score}</strong></span>` : ''
  ].join('');
  const id = esc(p.id);
  return `
    <div class="practice-card${isMine ? ' mine' : ''}">
      <div class="pc-head">
        <div class="pc-avatar">${esc(String(p.name || '?').charAt(0))}</div>
        <div class="pc-name">${esc(p.name || '')}${isMine ? '<span class="pc-you">あなた</span>' : ''}</div>
        ${isMine ? `<button class="btn-action pc-edit" data-practice-edit="${id}">編集</button>` : ''}
      </div>
      ${stats ? `<div class="pc-stats">${stats}</div>` : ''}
      ${sections || '<div class="pc-empty">（項目の記入なし）</div>'}
      ${p.hasPhoto ? `<button class="pc-photo-btn" data-practice-photo="${id}">📷 写真を見る</button>` : ''}
      <div class="pc-actions">
        <button class="pc-act${liked ? ' liked' : ''}" data-practice-like="${id}" aria-pressed="${liked}">
          <svg viewBox="0 0 24 24" fill="${liked ? 'currentColor' : 'none'}" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><path d="M20.8 4.6a5.5 5.5 0 0 0-7.8 0L12 5.7l-1-1.1a5.5 5.5 0 0 0-7.8 7.8l1 1.1L12 21l7.8-7.5 1-1.1a5.5 5.5 0 0 0 0-7.8z"/></svg>
          いいね ${likes.length || ''}
        </button>
        <button class="pc-act" data-practice-comments="${id}">
          <svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><path d="M21 11.5a8.4 8.4 0 0 1-9 8.4 8.6 8.6 0 0 1-3.8-.9L3 21l1.9-5.2A8.4 8.4 0 0 1 12 3.1a8.4 8.4 0 0 1 9 8.4z"/></svg>
          コメント ${p.commentCount > 0 ? p.commentCount : ''}
        </button>
      </div>
    </div>`;
}

// 箇条書きのテキスト（1行1項目）→ 配列
function parsePracticeLines(text) {
  return String(text || '')
    .split('\n')
    .map(s => s.replace(/^\s*[・\-*●•]\s*/, '').trim())
    .filter(Boolean)
    .slice(0, PRACTICE_MAX_ITEMS)
    .map(s => s.slice(0, PRACTICE_MAX_ITEM_CHARS));
}

function parsePracticeNumber(raw, max) {
  const s = String(raw || '').trim();
  if (s === '') return null;
  const n = Number(s);
  return Number.isInteger(n) && n >= 0 && n <= max ? n : NaN;
}

function openPracticeEditor() {
  if (!currentMemberName || !myUid()) { alert('ログインしてください。'); return; }
  const id = practiceIdFor(practiceSelectedDate, myUid());
  const existing = practiceLogs[id];
  const sel = new Date(practiceSelectedDate.replace(/-/g, '/'));
  document.getElementById('practice-modal-title').textContent =
    `${sel.getMonth() + 1}月${sel.getDate()}日（${WEEKDAYS[sel.getDay()]}）の練習${existing ? 'を編集' : 'を記録'}`;
  PRACTICE_SECTIONS.forEach(s => {
    document.getElementById(`pr-${s.key}`).value = existing && Array.isArray(existing[s.key]) ? existing[s.key].join('\n') : '';
  });
  document.getElementById('pr-balls').value = existing && Number.isInteger(existing.balls) ? existing.balls : '';
  document.getElementById('pr-score').value = existing && Number.isInteger(existing.score) ? existing.score : '';
  practicePhotoDataUrl = '';
  practiceRemovePhoto = false;
  const photoInput = document.getElementById('pr-photo');
  if (photoInput) photoInput.value = '';
  updatePracticePhotoUI(!!(existing && existing.hasPhoto));
  document.getElementById('pr-delete-btn').style.display = existing ? '' : 'none';
  document.getElementById('practice-modal').style.display = 'flex';
}

function updatePracticePhotoUI(hasExisting) {
  const preview = document.getElementById('pr-photo-preview');
  const img = document.getElementById('pr-photo-img');
  const note = document.getElementById('pr-photo-note');
  if (practicePhotoDataUrl) {
    img.src = practicePhotoDataUrl;
    preview.style.display = 'flex';
    note.textContent = '';
  } else {
    img.removeAttribute('src');
    preview.style.display = 'none';
    note.textContent = hasExisting && !practiceRemovePhoto ? '写真が添付されています（新しく選ぶと置き換え）' : '';
  }
  const removeBtn = document.getElementById('pr-photo-remove');
  if (removeBtn) removeBtn.style.display = (practicePhotoDataUrl || (hasExisting && !practiceRemovePhoto)) ? '' : 'none';
}

function practiceHasExistingPhoto() {
  const existing = practiceLogs[practiceIdFor(practiceSelectedDate, myUid())];
  return !!(existing && existing.hasPhoto);
}

async function onPracticePhotoSelected(input) {
  const file = input.files && input.files[0];
  if (!file) return;
  if (!file.type.startsWith('image/')) {
    alert('画像ファイルを選択してください。');
    input.value = '';
    return;
  }
  try {
    practicePhotoDataUrl = await compressPhoto(file);
    practiceRemovePhoto = false;
  } catch (e) {
    console.warn('Photo processing failed:', e);
    alert('この画像は読み込めませんでした。別の写真（JPEG・PNG）を選んでください。');
    practicePhotoDataUrl = '';
    input.value = '';
  }
  updatePracticePhotoUI(practiceHasExistingPhoto());
}

function removePracticePhoto() {
  practicePhotoDataUrl = '';
  practiceRemovePhoto = true;
  const input = document.getElementById('pr-photo');
  if (input) input.value = '';
  updatePracticePhotoUI(practiceHasExistingPhoto());
}

async function savePractice() {
  const uid = myUid();
  if (!currentMemberName || !uid) { alert('ログインしてください。'); return; }
  const date = practiceSelectedDate;
  const id = practiceIdFor(date, uid);
  const existing = practiceLogs[id];

  const fields = {};
  PRACTICE_SECTIONS.forEach(s => { fields[s.key] = parsePracticeLines(document.getElementById(`pr-${s.key}`).value); });
  const balls = parsePracticeNumber(document.getElementById('pr-balls').value, 10000);
  const score = parsePracticeNumber(document.getElementById('pr-score').value, 300);
  if (Number.isNaN(balls)) { alert('球数は0〜10000の整数で入力してください。'); return; }
  if (Number.isNaN(score)) { alert('スコアは0〜300の整数で入力してください。'); return; }
  const empty = PRACTICE_SECTIONS.every(s => fields[s.key].length === 0) && balls === null && score === null
    && !practicePhotoDataUrl && !(existing && existing.hasPhoto && !practiceRemovePhoto);
  if (empty) { alert('練習内容を1つ以上入力してください。'); return; }

  const hasPhoto = practicePhotoDataUrl ? true : (existing ? !!existing.hasPhoto && !practiceRemovePhoto : false);
  const now = Date.now();
  const batch = writeBatch(db);
  const ref = doc(db, 'practiceLogs', id);
  if (existing) {
    // いいね・コメント数は触らない（他の人の操作と競合しないように）
    batch.update(ref, { name: currentMemberName, ...fields, balls, score, hasPhoto, updatedAt: now });
  } else {
    batch.set(ref, { uid, name: currentMemberName, date, ...fields, balls, score, hasPhoto, likes: [], commentCount: 0, createdAt: now, updatedAt: now });
  }
  if (practicePhotoDataUrl) batch.set(doc(db, 'practicePhotos', id), { data: practicePhotoDataUrl });
  else if (existing && existing.hasPhoto && practiceRemovePhoto) batch.delete(doc(db, 'practicePhotos', id));

  try {
    await batch.commit();
  } catch (e) {
    console.error('Practice save failed:', e);
    alert(`保存に失敗しました。もう一度お試しください。\n（${e && e.code ? e.code : 'unknown'}）`);
    return;
  }
  closeModal('practice-modal');
}

async function deletePractice() {
  const uid = myUid();
  const id = practiceIdFor(practiceSelectedDate, uid);
  const existing = practiceLogs[id];
  if (!existing) return;
  if (!(await askConfirm('この日の自分の練習記録を削除しますか？\n（いいね・コメント・写真も削除されます）'))) return;
  try {
    const batch = writeBatch(db);
    const comments = await getDocs(collection(db, 'practiceLogs', id, 'comments'));
    comments.forEach(c => batch.delete(c.ref));
    if (existing.hasPhoto) batch.delete(doc(db, 'practicePhotos', id));
    batch.delete(doc(db, 'practiceLogs', id));
    await batch.commit();
  } catch (e) {
    console.error('Practice delete failed:', e);
    alert('削除に失敗しました。もう一度お試しください。');
    return;
  }
  closeModal('practice-modal');
}

async function togglePracticeLike(id) {
  const uid = myUid();
  const p = practiceLogs[id];
  if (!uid || !p) return;
  const liked = Array.isArray(p.likes) && p.likes.includes(uid);
  try {
    await updateDoc(doc(db, 'practiceLogs', id), { likes: liked ? arrayRemove(uid) : arrayUnion(uid) });
  } catch (e) {
    console.warn('Like failed:', e);
    alert('いいねできませんでした。もう一度お試しください。');
  }
}

async function showPracticePhoto(id) {
  try {
    const snap = await getDoc(doc(db, 'practicePhotos', id));
    const p = practiceLogs[id];
    openPhotoViewer(snap.exists() ? snap.data().data : '', p ? `${p.name}さんの写真` : '練習の写真');
  } catch (e) {
    console.warn('Photo load failed:', e);
    alert('写真を読み込めませんでした。');
  }
}

function openPracticeComments(id) {
  const p = practiceLogs[id];
  if (!p) return;
  practiceCommentsPostId = id;
  document.getElementById('practice-comments-title').textContent = `${p.name}さんの練習へのコメント`;
  document.getElementById('practice-comment-input').value = '';
  const list = document.getElementById('practice-comments-list');
  list.innerHTML = '<div class="empty-state">読み込み中...</div>';
  if (practiceCommentsUnsub) practiceCommentsUnsub();
  practiceCommentsUnsub = onSnapshot(
    query(collection(db, 'practiceLogs', id, 'comments'), orderBy('createdAt', 'asc'), limit(200)),
    snap => {
      const uid = myUid();
      const staff = isStaffRole();
      const owner = practiceLogs[id] && practiceLogs[id].uid === uid;
      list.innerHTML = snap.empty
        ? '<div class="empty-state">まだコメントはありません</div>'
        : snap.docs.map(d => {
          const c = d.data();
          const canDelete = c.uid === uid || staff || owner;
          return `
            <div class="comment-item">
              <div class="comment-head">
                <span class="comment-name">${esc(c.name || '')}</span>
                <span class="comment-time">${esc(new Date(c.createdAt || 0).toLocaleString('ja-JP', { month: 'numeric', day: 'numeric', hour: '2-digit', minute: '2-digit' }))}</span>
                ${canDelete ? `<button class="comment-del" data-comment-del="${esc(d.id)}" aria-label="コメントを削除">削除</button>` : ''}
              </div>
              <div class="comment-text">${esc(c.text || '')}</div>
            </div>`;
        }).join('');
    },
    e => {
      console.warn('Comments listen failed:', e);
      list.innerHTML = '<div class="empty-state">コメントを読み込めませんでした</div>';
    }
  );
  document.getElementById('practice-comments-modal').style.display = 'flex';
}

function closePracticeComments() {
  if (practiceCommentsUnsub) { practiceCommentsUnsub(); practiceCommentsUnsub = null; }
  practiceCommentsPostId = '';
  closeModal('practice-comments-modal');
}

async function sendPracticeComment() {
  const id = practiceCommentsPostId;
  const uid = myUid();
  const input = document.getElementById('practice-comment-input');
  const text = input.value.trim();
  if (!id || !uid) return;
  if (!text) return;
  if (text.length > 300) { alert('コメントは300文字以内で入力してください。'); return; }
  const batch = writeBatch(db);
  batch.set(doc(collection(db, 'practiceLogs', id, 'comments')), { uid, name: currentMemberName, text, createdAt: Date.now() });
  batch.update(doc(db, 'practiceLogs', id), { commentCount: increment(1) });
  try {
    await batch.commit();
    input.value = '';
  } catch (e) {
    console.error('Comment failed:', e);
    alert('コメントを送信できませんでした。もう一度お試しください。');
  }
}

async function deletePracticeComment(commentId) {
  const id = practiceCommentsPostId;
  if (!id || !(await askConfirm('このコメントを削除しますか？'))) return;
  const batch = writeBatch(db);
  batch.delete(doc(db, 'practiceLogs', id, 'comments', commentId));
  batch.update(doc(db, 'practiceLogs', id), { commentCount: increment(-1) });
  try {
    await batch.commit();
  } catch (e) {
    console.error('Comment delete failed:', e);
    alert('コメントを削除できませんでした。');
  }
}

const practiceViewEl = document.getElementById('practice-view');
if (practiceViewEl) {
  practiceViewEl.addEventListener('click', e => {
    const cell = e.target.closest('[data-practice-date]');
    if (cell) { selectPracticeDate(cell.dataset.practiceDate); return; }
    const like = e.target.closest('[data-practice-like]');
    if (like) { togglePracticeLike(like.dataset.practiceLike); return; }
    const com = e.target.closest('[data-practice-comments]');
    if (com) { openPracticeComments(com.dataset.practiceComments); return; }
    const photo = e.target.closest('[data-practice-photo]');
    if (photo) { showPracticePhoto(photo.dataset.practicePhoto); return; }
    if (e.target.closest('[data-practice-edit]')) openPracticeEditor();
  });
}

const practiceCommentsListEl = document.getElementById('practice-comments-list');
if (practiceCommentsListEl) {
  practiceCommentsListEl.addEventListener('click', e => {
    const del = e.target.closest('[data-comment-del]');
    if (del) deletePracticeComment(del.dataset.commentDel);
  });
}

/* ============ 振替回数設定（config/settings。前期・後期ごとに admin / 幹部が設定） ============ */
const MAX_RESCHEDULE_LIMIT = 99;

function isValidMaxReschedule(n) {
  return Number.isInteger(n) && n >= 0 && n <= MAX_RESCHEDULE_LIMIT;
}

function openLimitModal() {
  document.getElementById('dropdown-menu').classList.remove('show');
  if (!requireStaff()) return;
  document.getElementById('limit-input').value = maxReschedulePerDay;
  document.getElementById('limit-modal').style.display = 'flex';
}

async function saveLimit() {
  if (!requireStaff()) return;
  const raw = document.getElementById('limit-input').value.trim();
  const n = Number(raw);
  if (raw === '' || !isValidMaxReschedule(n)) {
    alert(`振替可能回数は0〜${MAX_RESCHEDULE_LIMIT}の整数で入力してください。`);
    return;
  }
  if (!(await askConfirm(`今期の振替可能回数を「曜日ごとに${n}回」に変更しますか？\n（全員に即時反映されます）`))) return;
  try {
    await setDoc(doc(db, 'config', 'settings'), {
      maxReschedule: n,
      updatedAt: new Date().toLocaleString('ja-JP'),
      updatedBy: currentMemberName || ''
    }, { merge: true });
  } catch (e) {
    console.warn('Limit save failed:', e);
    alert('保存に失敗しました。もう一度お試しください。');
    return;
  }
  closeModal('limit-modal');
  alert(`今期の振替可能回数を曜日ごとに${n}回に設定しました。`);
}

/* ============ ルール確認（config/rules。閲覧は全員、編集は admin / 幹部） ============ */
const RULES_MAX_LENGTH = 5000;
let rulesData = { text: '', updatedAt: '', updatedBy: '' };

function renderRulesView() {
  const textEl = document.getElementById('rules-text');
  const metaEl = document.getElementById('rules-meta');
  const hasText = !!rulesData.text.trim();
  textEl.textContent = hasText ? rulesData.text : 'ルールはまだ登録されていません。';
  textEl.classList.toggle('empty', !hasText);
  metaEl.textContent = rulesData.updatedAt
    ? `最終更新: ${rulesData.updatedAt}${rulesData.updatedBy ? `（${rulesData.updatedBy}）` : ''}`
    : '';
}

function setRulesEditMode(on) {
  const staff = isStaffRole();
  const show = (id, v) => { const el = document.getElementById(id); if (el) el.style.display = v ? '' : 'none'; };
  show('rules-view', !on);
  show('rules-edit', on);
  show('rules-edit-btn', staff && !on);
  show('rules-cancel-btn', on);
  show('rules-save-btn', on);
  show('rules-close-btn', !on);
}

async function openRulesModal() {
  document.getElementById('dropdown-menu').classList.remove('show');
  setRulesEditMode(false);
  document.getElementById('rules-text').textContent = '読み込み中...';
  document.getElementById('rules-meta').textContent = '';
  document.getElementById('rules-modal').style.display = 'flex';
  try {
    const snap = await getDoc(doc(db, 'config', 'rules'));
    const d = snap.exists() ? snap.data() : {};
    rulesData = {
      text: typeof d.text === 'string' ? d.text : '',
      updatedAt: typeof d.updatedAt === 'string' ? d.updatedAt : '',
      updatedBy: typeof d.updatedBy === 'string' ? d.updatedBy : ''
    };
    renderRulesView();
  } catch (e) {
    console.warn('Rules load failed:', e);
    document.getElementById('rules-text').textContent = 'ルールの読み込みに失敗しました。通信状況を確認してください。';
  }
}

function startRulesEdit() {
  if (!requireStaff()) return;
  document.getElementById('rules-input').value = rulesData.text;
  setRulesEditMode(true);
}

function cancelRulesEdit() {
  setRulesEditMode(false);
}

async function saveRules() {
  if (!requireStaff()) return;
  const text = document.getElementById('rules-input').value;
  if (text.length > RULES_MAX_LENGTH) {
    alert(`ルールは${RULES_MAX_LENGTH}文字以内で入力してください。`);
    return;
  }
  const next = { text, updatedAt: new Date().toLocaleString('ja-JP'), updatedBy: currentMemberName || '' };
  try {
    await setDoc(doc(db, 'config', 'rules'), next);
  } catch (e) {
    console.warn('Rules save failed:', e);
    alert('ルールの保存に失敗しました。もう一度お試しください。');
    return;
  }
  rulesData = next;
  renderRulesView();
  setRulesEditMode(false);
  alert('ルールを保存しました。');
}

function openDataModal() {
  document.getElementById('dropdown-menu').classList.remove('show');
  if (!requireStaff()) return;
  document.getElementById('data-modal').style.display = 'flex';
}

function exportData() {
  if (!requireStaff()) return;
  const backup = {
    version: 2,
    masterConfig,
    shiftOverrides: overrides,
    userDayRescheduleCounts,
    pendingRequests,
    exportedAt: new Date().toISOString()
  };
  const blob = new Blob([JSON.stringify(backup, null, 2)], { type: 'application/json' });
  const url = URL.createObjectURL(blob);
  const a = document.createElement('a');
  a.href = url;
  a.download = `oakra_shift_backup_${formatDate(new Date())}.json`;
  a.click();
  URL.revokeObjectURL(url);
}

function importData(event) {
  if (!requireStaff()) return;
  const input = event.target;
  const file = input.files[0];
  if (!file) return;

  const reader = new FileReader();
  reader.onload = e => {
    try {
      const data = JSON.parse(e.target.result);
      if (!data || typeof data.masterConfig !== 'object' || typeof data.userDayRescheduleCounts !== 'object') {
        alert('無効なバックアップファイルフォーマットです。');
        return;
      }
      Object.keys(overrides).forEach(d => dirty.dates.add(d));
      masterConfig = sanitizeMaster(data.masterConfig);
      userDayRescheduleCounts = data.userDayRescheduleCounts || {};
      // 新形式(v2)・旧形式(customShifts)どちらも読み込める
      if (data.shiftOverrides && typeof data.shiftOverrides === 'object') {
        overrides = data.shiftOverrides;
      } else if (data.customShifts && typeof data.customShifts === 'object') {
        overrides = migrateLegacy(data.customShifts);
      } else {
        overrides = {};
      }
      Object.keys(overrides).forEach(d => dirty.dates.add(d));
      WEEKDAYS.forEach(d => dirty.days.add(d));
      dirty.master = true;
      closeModal('data-modal');
      saveStorage();
      alert('データを正常に復元しました。（申請データは復元されません）');
    } catch (err) {
      alert('ファイルの読み込みに失敗しました。');
    } finally {
      input.value = '';
    }
  };
  reader.readAsText(file);
}

function resetRescheduleCounts() {
  if (!requireStaff()) return;
  if (confirm('すべてのメンバーの「振替回数カウント」を初期化（0回に戻す）しますか？')) {
    userDayRescheduleCounts = {};
    WEEKDAYS.forEach(d => dirty.days.add(d));
    closeModal('data-modal');
    saveStorage();
    alert('振替回数を初期化しました。');
  }
}

function resetAllData() {
  if (!requireStaff()) return;
  if (confirm('【注意】すべてのデータを削除して初期状態に戻しますか？')) {
    Object.keys(overrides).forEach(d => dirty.dates.add(d));
    pendingRequests.forEach(r => dirty.reqs.add(r.id));
    WEEKDAYS.forEach(d => dirty.days.add(d));
    dirty.master = true;
    masterConfig = clone(defaultMaster);
    overrides = {};
    userDayRescheduleCounts = {};
    pendingRequests = [];
    closeModal('data-modal');
    saveStorage();
    alert('すべてのデータを初期化しました。');
  }
}

/* ============ イベント委譲（inline onclick を廃止してXSS/引用符問題を回避） ============ */
const dayTabsEl = document.getElementById('day-tabs');
if (dayTabsEl) {
  dayTabsEl.addEventListener('click', e => {
    const tab = e.target.closest('.tab-item[data-date]');
    if (tab) selectDate(tab.dataset.date);
  });
}

const memberListEl = document.getElementById('member-list');
if (memberListEl) {
  memberListEl.addEventListener('click', e => {
    const btn = e.target.closest('button[data-action]');
    if (!btn) return;
    const item = getShiftObjectsForDate(selectedDateStr)[parseInt(btn.dataset.index, 10)];
    if (!item) return;

    switch (btn.dataset.action) {
      case 'remove-free': removeFreeShift(item); break;
      case 'cancel-transfer': cancelReschedule(item); break;
      case 'reschedule': openRescheduleModal(item.name, parseInt(btn.dataset.index, 10)); break;
      case 'special': openSpecialRequestModal(item.name, parseInt(btn.dataset.index, 10)); break;
    }
  });
}

const allHistoryEl = document.getElementById('all-history-list');
if (allHistoryEl) {
  allHistoryEl.addEventListener('click', e => {
    const btn = e.target.closest('button[data-hist-cancel]');
    if (!btn) return;
    const { name, origin, target, type } = btn.dataset;
    cancelReschedule({ name, originDate: origin, type: type === 'special_transfer' ? 'special_transfer' : 'transfer' }, target);
  });
}

const historyListEl = document.getElementById('transfer-history-list');
if (historyListEl) {
  historyListEl.addEventListener('click', e => {
    const reqBtn = e.target.closest('button[data-req-action]');
    if (reqBtn) {
      const id = Number(reqBtn.dataset.id);
      if (reqBtn.dataset.reqAction === 'approve') approveRequest(id);
      else if (reqBtn.dataset.reqAction === 'reject') rejectRequest(id);
      return;
    }
    const btn = e.target.closest('button[data-hist-cancel]');
    if (!btn) return;
    const { name, origin, target, type } = btn.dataset;
    cancelReschedule({ name, originDate: origin, type: type === 'special_transfer' ? 'special_transfer' : 'transfer' }, target);
  });
}

const reqListEl = document.getElementById('requests-list');
if (reqListEl) {
  reqListEl.addEventListener('click', e => {
    const photoBtn = e.target.closest('button[data-req-photo]');
    if (photoBtn) { showRequestPhoto(Number(photoBtn.dataset.id)); return; }
    const btn = e.target.closest('button[data-req-action]');
    if (!btn) return;
    const id = Number(btn.dataset.id);
    if (btn.dataset.reqAction === 'approve') approveRequest(id);
    else if (btn.dataset.reqAction === 'reject') rejectRequest(id);
  });
}

/* ============ 起動 ============ */
if ('serviceWorker' in navigator) {
  navigator.serviceWorker.register('sw.js').catch(err => console.warn('SW registration failed', err));
}

// type="module" ではHTMLのonclickから関数が見えないので、windowに公開する
Object.assign(window, {
  handleLogin, handleLogout, toggleDropdownMenu, openRequestsModal, openMasterConfig,
  openRulesModal, startRulesEdit, cancelRulesEdit, saveRules, openLimitModal, saveLimit, onReqPhotoSelected, clearReqPhoto,
  openDataModal, changeWeek, addFreeShift, toggleReqTypeUI, closeModal, submitSpecialRequest,
  saveMasterConfig, executeReschedule, exportData, importData, resetRescheduleCounts, resetAllData,
  switchView, showTab, showSwitcher, enterApp, toggleClosedDay, changeCalendarMonth, onCalendarDateClick,
  changePracticeMonth, openPracticeEditor, onPracticePhotoSelected, removePracticePhoto, savePractice, deletePractice,
  closePracticeComments, sendPracticeComment,
  toggleExtensionMode, submitExtensionRequest, openAllHistory, showSignup, showLogin, handleSignup, openRolesModal, changeUserRole, sendPasswordResetEmailForUser, deleteUserAccount, toggleUserDetail,
  addMasterMember, removeMasterMember,
  renderMyShift, openQuickRescheduleModal, toggleQuickExtensionMode, submitQuickExtension, selectQuickTargetDate, onQuickCustomDateSelect, confirmQuickReschedule,
  jumpToShiftDetail, cancelReschedule, removeFreeShift
});
