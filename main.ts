// tiny-spreadsheet: an evaluator for make.fun's formula subset (SPEC.md in the kit), with its coercions, errors and #CIRC!.
import{mkdirSync as mk,readdirSync as rd,readFileSync as rf,writeFileSync as wf}from'node:fs';
import{join}from'node:path';
const E={},CL='#DIV/0! #VALUE! #REF! #NAME? #N/A #NUM! #CIRC!'.split(' ');
for(const c of CL)E[c]={e:c};
const[DIV,VAL,REF,NAM,NA,NUM,CIRC]=CL.map(c=>E[c]);
const TH=e=>{throw e};
const isE=v=>v!==null&&typeof v==='object'&&typeof v.e==='string',isN=v=>typeof v==='number',isS=v=>typeof v==='string',isB=v=>typeof v==='boolean';
const fin=x=>{if(!Number.isFinite(x))throw NUM;return x},fl=Math.floor;
const TOK=/\s*(?:(\d+(?:\.\d+)?)|("(?:[^"]|"")*")|(\$?[A-Z]\$?[1-9]\d{0,2}(?::\$?[A-Z]\$?[1-9]\d{0,2})?)(?![A-Za-z0-9_.(])|([A-Za-z_][A-Za-z0-9_.]*)|(<>|<=|>=|[-+*/^&=<>%(),]))/y;
const cf=s=>[s.charCodeAt(0)-64,+s.slice(1)];
let PD=null;
function parse(src){
const ts=[];let m;TOK.lastIndex=0;
while(TOK.lastIndex<src.length&&(m=TOK.exec(src)))ts.push(m);
let i=0;const op=v=>ts[i]?.[5]===v;
const prim=()=>{
const t=ts[i++];
if(t[1])return['l',+t[1]];
if(t[2])return['l',t[2].slice(1,-1).replaceAll('""','"')];
if(t[3]){const[p,q=p]=t[3].replaceAll('$','').split(':').map(cf);const g=['g',[Math.min(p[0],q[0]),Math.min(p[1],q[1]),Math.max(p[0],q[0]),Math.max(p[1],q[1])],p===q];PD.push(g[1]);return g}
if(t[4]){const w=t[4].toUpperCase(),a=[];if(!op('('))return w==='TRUE'?['l',true]:w==='FALSE'?['l',false]:['w',w];for(i++;!op(')');op(',')&&i++)a.push(expr(0));i++;return['f',w,a]}
const e=expr(0);i++;return e};
const un=()=>op('-')||op('+')?['n',ts[i++][5],un()]:prim();
const BP={'=':1,'<>':1,'<':1,'>':1,'<=':1,'>=':1,'&':2,'+':3,'-':3,'*':4,'/':4,'^':5};
const expr=b=>{let a=un();for(;;){if(op('%')){i++;a=['p',a];continue}const o=ts[i]?.[5],p=BP[o];if(p===undefined||p<b)return a;i++;a=['b',o,a,expr(p+1)]}};
return expr(0)}
function workbook(text){
const C=new Map(),R=[];
for(const line of text.split('\n')){
if(!line)continue;
const[ref,s]=line.split('\t'),[c,r]=cf(ref),x={ref,c,r,f:s[0]==='=',v:undefined};
if(x.f){PD=[];x.ast=parse(s.slice(1));x.dep=PD;R.push(x)}
else x.v=s[0]==="'"?s.slice(1):s==='TRUE'?true:s==='FALSE'?false:/^-?\d+(\.\d+)?$/.test(s)?+s:s;
C.set(r*32+c,x)}
const D=new Map();
for(const x of R){const set=new Set();for(const q of x.dep)for(let r=q[1];r<=q[3];r++)for(let c=q[0];c<=q[2];c++){const g=C.get(r*32+c);if(g&&g.f)set.add(g)}D.set(x,set)}
const Y=new Set();
for(const x of R){const seen=new Set(),st=[...D.get(x)];while(st.length){const w=st.pop();if(w===x){Y.add(x);break}if(!seen.has(w)){seen.add(w);for(const y of D.get(w))st.push(y)}}}
const cv=(c,r)=>{const x=C.get(r*32+c);if(!x)return null;if(!x.f)return x.v;if(Y.has(x))throw CIRC;if(x.v===undefined){try{const v=ev(x.ast);x.v=v===null?0:v}catch(e){if(!isE(e))throw e;x.v=e}}if(isE(x.v))throw x.v;return x.v};
const NRE=/^\s*([+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d+)?)\s*(%?)\s*$/;
const tn=v=>{if(isN(v))return v;if(v===null)return 0;if(isB(v))return v?1:0;const m=NRE.exec(v);if(!m)throw VAL;return m[2]?+m[1]/100:+m[1]};
const tt=v=>{if(isS(v))return v;if(v===null)return'';if(isB(v))return v?'TRUE':'FALSE';return v===0?'0':String(Number(v.toPrecision(15)))};
const tb=v=>{if(isB(v))return v;if(v===null)return false;if(isN(v))return v!==0;const u=v.toUpperCase();return u==='TRUE'?true:u==='FALSE'?false:TH(VAL)};
const rk=v=>isN(v)?0:isS(v)?1:2;
const od=(a,b)=>{
if(a===null||b===null){if(a===null&&b===null)return 0;if(a===null)a=isN(b)?0:isS(b)?'':false;else b=isN(a)?0:isS(a)?'':false}
const ra=rk(a),rb=rk(b);
if(ra!==rb)return ra<rb?-1:1;
if(ra===1){const x=a.toLowerCase(),y=b.toLowerCase();return x<y?-1:x>y?1:0}
const x=Number(a),y=Number(b);return x<y?-1:x>y?1:0};
const rc=n=>n[0]==='g'?n[1]:null;
const cs=(q,k)=>{const o=[];for(let r=q[1];r<=q[3];r++)for(let c=q[0];c<=q[2];c++){if(k){try{o.push(cv(c,r))}catch(e){o.push(e)}}else o.push(cv(c,r))}return o};
const ns=A=>{const o=[];for(const a of A){const q=rc(a);if(q){for(const v of cs(q))if(isN(v))o.push(v)}else o.push(tn(ev(a)))}return o};
const lk=(v,l,t)=>{let f=-1;for(let k=0;k<l.length;k++){const x=l[k];if(x===null||isE(x)||rk(x)!==rk(v))continue;const o=od(x,v);if(!t){if(!o)return k}else if(t===1?o<=0:o>=0)f=k;else break}return f};
const wi=a=>Math.trunc(tn(ev(a)));
const qr=a=>{const q=rc(a);if(!q)throw VAL;return q};
const agg=(A,m)=>{const xs=ns(A);let s=m>1&&xs.length?xs[0]:0;for(const x of xs)s=m===2?(x<s?x:s):m===3?(x>s?x:s):s+x;return m===0?fin(s):m===1?(xs.length?fin(s/xs.length):TH(DIV)):s};
const side=(A,l)=>{const t=tt(ev(A[0])),n=A.length===2?wi(A[1]):1;if(n<0)throw VAL;return l?t.slice(0,n):n===0?'':t.slice(-n)};
const part=(A,k)=>{const n=fl(tn(ev(A[0])));if(n<61||n>2958465)throw NUM;const d=new Date((n-25569)*864e5);return[d.getUTCFullYear(),d.getUTCMonth()+1,d.getUTCDate()][k]};
const F={
SUM:A=>agg(A,0),AVERAGE:A=>agg(A,1),MIN:A=>agg(A,2),MAX:A=>agg(A,3),
COUNT:A=>{let n=0;for(const a of A){const q=rc(a);if(q){for(const v of cs(q,1))if(isN(v))n++}else{let v;try{v=ev(a)}catch(e){continue}if(isN(v)||isB(v)||(isS(v)&&!isE2(v)))n++}}return n},
IF:A=>tb(ev(A[0]))?ev(A[1]):A.length===3?ev(A[2]):false,
VLOOKUP:A=>{const v=ev(A[0]);if(v===null)throw NA;const q=qr(A[1]),col=wi(A[2]),ap=A.length===4?tb(ev(A[3])):true;if(col<1)throw VAL;if(col>q[2]-q[0]+1)throw REF;const k=lk(v,cs([q[0],q[1],q[0],q[3]],1),ap?1:0);return k<0?TH(NA):cv(q[0]+col-1,q[1]+k)},
INDEX:A=>{const q=qr(A[0]);let row=wi(A[1]),col=1;if(A.length===3)col=wi(A[2]);else if(q[1]===q[3]&&q[2]>q[0]){col=row;row=1}if(row<1||col<1)throw VAL;if(row>q[3]-q[1]+1||col>q[2]-q[0]+1)throw REF;return cv(q[0]+col-1,q[1]+row-1)},
MATCH:A=>{const v=ev(A[0]);if(v===null)throw NA;const q=qr(A[1]);let t=1;if(A.length===3)t=Math.sign(wi(A[2]));if(q[1]!==q[3]&&q[0]!==q[2])throw NA;const k=lk(v,cs(q,1),t);return k<0?TH(NA):k+1},
CONCAT:A=>{let s='';for(const a of A){const q=rc(a);for(const v of q?cs(q):[ev(a)])s+=tt(v)}return s},
LEFT:A=>side(A,1),RIGHT:A=>side(A,0),
LEN:A=>tt(ev(A[0])).length,
DATE:A=>{const y=wi(A[0]),m=wi(A[1]),d=wi(A[2]);if(y<1900||y>9999)throw NUM;const s=Date.UTC(y,m-1,d)/864e5+25569;if(s<61||s>2958465)throw NUM;return s},
YEAR:A=>part(A,0),MONTH:A=>part(A,1),DAY:A=>part(A,2)};
const isE2=v=>{try{tn(v);return false}catch(e){return true}};
function ev(n){
const k=n[0];
if(k==='l')return n[1];
if(k==='g'){if(!n[2])throw VAL;return cv(n[1][0],n[1][1])}
if(k==='w')throw NAM;
if(k==='n'){const v=ev(n[2]);if(n[1]==='+')return v;const x=tn(v);return x===0?0:-x}
if(k==='p')return tn(ev(n[1]))/100;
if(k==='f'){const f=F[n[1]];if(!f)throw NAM;return f(n[2])}
const a=ev(n[2]),b=ev(n[3]),op=n[1];
if(op==='&')return tt(a)+tt(b);
if(op==='='||op==='<>'||op==='<'||op==='>'||op==='<='||op==='>='){const o=od(a,b);return op==='='?o===0:op==='<>'?o!==0:op==='<'?o<0:op==='>'?o>0:op==='<='?o<=0:o>=0}
const x=tn(a),y=tn(b);
if(op==='+')return fin(x+y);
if(op==='-')return fin(x-y);
if(op==='*')return fin(x*y);
if(op==='/'){if(y===0)throw DIV;return fin(x/y)}
if(x===0&&y===0)throw NUM;
if(x===0&&y<0)throw DIV;
const p=Math.pow(x,y);if(Number.isNaN(p))throw NUM;return fin(p)}
const fmt=v=>isE(v)?v.e:isB(v)?(v?'TRUE':'FALSE'):isS(v)?JSON.stringify(v):v===null?'0':String(v===0?0:v);
return R.map(x=>{let v;try{v=cv(x.c,x.r)}catch(e){v=e}return x.ref+'\t'+fmt(v)+'\n'}).join('')}
const I=process.env.MAKEFUN_INPUT_DIR??'/input',O=process.env.MAKEFUN_OUTPUT_DIR??'/output';
for(const id of rd(I).sort()){mk(join(O,id),{recursive:true});wf(join(O,id,'values.txt'),workbook(rf(join(I,id,'workbook.txt'),'utf8')))}
