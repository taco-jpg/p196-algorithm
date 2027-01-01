/*
Asynchronous two-pump backward obstruction, 2027-01-01.
Original decimal reverse-and-add. Standalone exact JS replay; NOT a Lean
kernel certificate, NOT a Lychrel existence proof. Run: node this-file.js

Input source: Git blob 3f6d411a88c353f6f697281b23dff88aa469364f.
Birth code 9fb760b9450d448f91b5cd415beaa13a0da98f3a.
Contact code 84d5009a65d2260703d6db9fcfe440533fa83270.
NestedVariableRecharge main 97c767e262f004b3acb68a906aac1a7b04043cb8.

PROOF OF THE ALL-PARAMETER SCOPE (not just numerical sampling).
Fold a positive true-width numeral into outside-in mirror sums q_i in 0..18
and center c=twice its middle digit, or null. A physical clock has low carry
L, high carry H and, for growth, previous high digit delay. The carry()
function derives all of these from actual q,c; addRev() independently adds
the original numeral to its reversal digit by digit. A singleton with
equal full incoming/outgoing port can be inserted any number of times:
it reproduces a corresponding pair in the actual successor, leaves every
other actual output pair unchanged, and preserves the terminal and center.
Consequently an existing mismatched mirror pair survives. At the source
the canonical digit split has a mismatched leading pair. The verifier
checks actual numerals, true centers, full clocks and nonpalindromes for
the baseline with 1776 extra leading 9 coefficients.

For arbitrary u,e >= 0, add u further 9's at source cut 60 and e zeros
at source cut 3125 (1349+1776). These two cuts are full-port singleton
loops for all first 451 clocks. At age451 the leading run is 18^(1907+u)
and the terminal run is 0^(955+e). The extra copies may be relocated
within their identical folded runs, without changing the folded word.
At subsequent ages 0..3225, fixed cut 1656 (also 1657 in baseline) is an
18 loop, and the terminal cut just before the last coefficient is a zero
loop with true center 0 or absent. If a growth adds a terminal pair, it
is zero by the checked port and center. Thus the moving terminal cut may
be reselected at the next age; the same expanded folded word results.
The baseline has >=4 terminal zeros. By induction the exact expanded
words have the same clocks, terminal structure, and original nonpal
chronology through age3677 (including the step from age3676).
At age3676 both tracked reservoirs have lengths 4+u,4+e and true c=0.
Source width is 6868+2(u+e); endpoint width 8283+2(u+e).
There is no independent choice of growth or center.

LITERAL ROOT OBSTRUCTION, ALL u,e:
The inverse transition tr() enumerates every physical ordinary column
and its next low/high carry and delay. Ignoring the center only
overapproximates true predecessors. From initial growth state (0,1,1)
the five-symbol source prefix 10,4,6,4,1 kills all paths. From flat state
(0,0,-1), after 60 columns the reachable set is all four bit pairs. Its
9-transition maps the set to itself, so any inserted 9 block preserves
the set. The fixed continuation through base index546 kills all paths,
before the second pump at 1349. Neither F nor G is a predecessor of
any source word. This excludes even a predecessor of the folded word,
not just of a particular digit split.

ONE-EXTRA-STEP NUMERICAL COALESCENCE OBSTRUCTION, ALL u,e:
For any two actual sources with the same next integer, their widths
differ by at most one. At equal width, the next integer fixes the
growth bit and determines the folded source uniquely. Indeed strip
the leading 1 for a growing source; scan remaining mirrored target
digits high,low with known outer carries l,h. Unknown inner carry
bits k,b must satisfy 10*k+b = high-low+l+10*h, and raw coefficient
x = low+10*k-l. The bit pair is unique, and the terminal equality
or doubled center is then forced. Hence equal-width numeric aliases
cannot exchange distinct folded stocks.

A strictly shorter source is possible only when the longer is F with
output leading 1, the shorter is G with width one less. In the exact
inverse above the paired digits for the shorter must be
high=hi[i+1], low=lo[i]. The verifier tests the first four pairs
for every age through 3676 inclusive. All 311 eligible clocks reject
via a non-bit carry or invalid raw coefficient; all other clocks are
excluded by width/leading digit. The pumps lie strictly beyond this
prefix, so the certificate is uniform for every u,e. This rules out
a shorter member with the same next actual integer, not longer
multi-clock coalescence chains.

CROSS-PHASE INTERSECTION OBSTRUCTION.
For every phase through 3677, compress each maximal constant run to
one symbol, retaining the actual center. Adding either independent
pump changes only the positive length of its run, not this signature.
The exact baseline signatures at all 3678 phases are distinct. Thus
no two different phase families intersect as folded words, regardless
of the two pump lengths or whether stock roles are exchanged. Within
one phase the two pumps occupy distinct runs, so the folded word also
determines both pump parameters. Combined with the fixed-width
numerical inverse and shorter-alias gate, this excludes equality of
next actual integers across distinct folded words anywhere among
the phase families through 3676. This does not exclude paths through
other folded families or arbitrary longer ancestry.

At the contact and one subsequent row, compose inverse column
transducers for all alternative calendars of lengths 2..5 having
strictly more growth bits than the actual equally long ancestry.
They all die in a finite ordinary prefix. The same prefix applies
for every u,e. This is only a bounded-depth result. It does NOT
establish a finite-root cover, an unbounded predecessor selector,
or existence. Longer variable-time backward paths remain open.
*/

const seed="9464179929096994030211342700990799746369232939511599999999999999999999999348840607670363523999939927568879695199090779985358999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985358997709099159697886572993999932536307670604884399299999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999935641799290969940302113427009907997463692329395115999999999999994899649908308630364992812997945399156035368280382276399972045967499981311992283082863530651993549799218299463036803809946884399999999999951159392329636479970990072431120304996909299714641000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000080000000000000600006000000000000000060000000000000000020000000000000400000500000090000000000000000040000070000000000094000000000000000000009000000500000400000000000002000200000000000000060000000000000000600006000000000000080000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000505000000000000000000002900000000000000000300000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000003000000000000000009200000000000000000000000000000000000000000600000000000000006000060000000000000800000020000001";
function verify(seed) {
  const A=(b,msg)=>{if(!b)throw Error(msg)};
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const fold=d=>({q:Array.from({length:Math.floor(d.length/2)},(_,i)=>d[i]+d[d.length-1-i]),c:d.length%2?2*d[Math.floor(d.length/2)]:null});
  const digits=(q,c)=>q.map(x=>Math.min(9,x)).concat(c===null?[]:[c/2],q.slice().reverse().map(x=>Math.max(0,x-9)));
  const addRev=d=>{let a=[],k=0;for(let i=0;i<d.length;i++){let v=d[i]+d[d.length-1-i]+k;a.push(v%10);k=Math.floor(v/10)}if(k)a.push(k);return a.reverse()};
  function carry(q,c){
    let m=q.length,L=Array(m+1).fill(0),H=Array(m+1).fill(0),lo=Array(m),hi=Array(m);
    for(let i=0;i<m;i++){let v=q[i]+L[i];L[i+1]=Math.floor(v/10);lo[i]=v%10}
    let cd=c===null?null:(c+L[m])%10;H[m]=c===null?L[m]:Math.floor((c+L[m])/10);
    for(let i=m-1;i>=0;i--){let v=q[i]+H[i+1];H[i]=Math.floor(v/10);hi[i]=v%10}
    let g=H[0],y=q.map((_,i)=>lo[i]+(g?(i?hi[i-1]:1):hi[i]));
    let z;if(c===null)z=g?2*hi[m-1]:null;else if(g){z=null;y.push(cd+hi[m-1])}else z=2*cd;
    return {q:y,c:z,g,L,H,lo,hi,d:(g?[1]:[]).concat(hi,cd===null?[]:[cd],lo.slice().reverse())};
  }
  function tr(s,y,g,first){
    let [l,h,d]=s,a=[];
    for(let x=first?1:0;x<=18;x++)for(let b=0;b<=1;b++){
      if(Math.floor((x+b)/10)!==h)continue;
      let lo=(x+l)%10,hi=(x+b)%10;
      if(lo+(g?d:hi)===y)a.push({s:[Math.floor((x+l)/10),b,g?hi:-1],x});
    }return a;
  }
  const stateSet=(ss,y,g,first)=>[...new Set(ss.flatMap(s=>tr(s,y,g,first).map(a=>a.s.join(","))))].sort().map(s=>s.split(",").map(Number));
  let raw=fold([...seed].map(Number));
  A(raw.c===null&&raw.q.length===1658,"base seed");
  let st=[[0,1,1]];
  for(let i=0;i<5;i++)st=stateSet(st,raw.q[i],1,i===0);
  A(st.length===0,"growth root gate");
  st=[[0,0,-1]];
  for(let i=0;i<60;i++)st=stateSet(st,raw.q[i],0,i===0);
  A(eq(st,[[0,0,-1],[0,1,-1],[1,0,-1],[1,1,-1]]),"four ports");
  A(eq(stateSet(st,9,0,false),st),"arbitrary 9 pump");
  let fail=-1;
  for(let i=60;i<raw.q.length;i++){st=stateSet(st,raw.q[i],0,false);if(!st.length){fail=i;break}}
  A(fail===546&&fail<1349,"flat root gate");
  // Test a shorter growing source for the same actual next integer.
  // When the longer source is flat with leading digit 1, the candidate
  // shorter source's target has low=lo[i], high=hi[i+1].
  function shortGate(s){
    if(s.g||s.hi[0]!==1)return null;
    let l=0,h=1;
    for(let i=0;i<4;i++){
      let z=s.hi[i+1]-s.lo[i]+l+10*h,b=((z%10)+10)%10,k=(z-b)/10;
      if(b>1||k<0||k>1)return {i,kind:"port"};
      let x=s.lo[i]+10*k-l;
      if(x<0||x>18||(!i&&!x))return {i,kind:"raw"};
      l=k;h=b;
    }throw Error("shorter numerical alias gate not rejected in first four pairs");
  }
  function loop(s,i){return s.L[i]===s.L[i+1]&&s.H[i]===s.H[i+1]&&(!s.g||(i?s.hi[i-1]:1)===s.hi[i])}
  function run(q,i,x){A(q[i]===x,"run marker");let a=i,b=i;while(a>0&&q[a-1]===x)a--;while(b<q.length&&q[b]===x)b++;return [a,b,b-a]}
  function prefixInverse(q,cl){
    let S=[cl.map(g=>[0,g,g?1:-1])];
    for(let i=0;i<100;i++){
      let out=new Map;
      for(let a of S){
        function go(j,y,ns){
          if(j<0){out.set(JSON.stringify(ns),ns);return}
          for(let {s,x} of tr(a[j],y,cl[j],i===0))go(j-1,x,[s,...ns]);
        }
        go(cl.length-1,q[i],[]);
      }
      S=[...out.values()];if(!S.length)return i;
    }throw Error("higher-growth alternative survives prefix");
  }
  let q=raw.q.slice(),c=raw.c;q.splice(60,0,...Array(1776).fill(9));
  let d=digits(q,c),start=d.length,cl=[],gates=[{},{}],grows=[0,0],minimumZero=Infinity,contact=null,extra=null,depths={};
  const phaseSignatures=new Set();
  A(start===6868,"contact source width");
  for(let t=0;t<=3677;t++){
    const s=carry(q,c),f=fold(d);
    const cuts=t<451?[60,3125]:[1656,q.length-1];
    let labels="",runIds=[],r=0;
    for(let i=0;i<q.length;){
      let j=i+1;while(j<q.length&&q[j]===q[i])j++;
      labels+=String.fromCharCode(48+q[i]);
      for(let k=0;k<2;k++)if(i<=cuts[k]&&cuts[k]<j)runIds[k]=r;
      r++;i=j;
    }
    A(runIds.length===2&&runIds[0]!==runIds[1],"distinct pump runs "+t);
    let signature=(c===null?"N":String(c))+":"+labels;
    A(!phaseSignatures.has(signature),"cross-phase intersection "+t);
    phaseSignatures.add(signature);
    A(eq(f.q,q)&&f.c===c,"actual fold "+t);
    A(d.some((x,i)=>x!==d[d.length-1-i]),"actual palindrome "+t);
    const actual=addRev(d);A(eq(actual,s.d),"actual arithmetic "+t);
    if(t<451){
      for(let i of [60,1349+1776])A(loop(s,i),"initial pump "+t+":"+i);
    }else if(t<=3676){
      for(let i of [1656,1657])A(q[i]===18&&s.q[i]===18&&loop(s,i),"contact leading pump "+t);
      let i=q.length-1;A(q[i]===0&&s.q[i]===0&&loop(s,i)&&(c===null||c===0)&&(s.c===null||s.c===0),"contact terminal pump "+t);
      minimumZero=Math.min(minimumZero,run(q,i,0)[2]);
    }
    if(t===451)A(c===0&&d.length===6981&&run(q,1656,18)[2]===1907&&run(q,q.length-1,0)[2]===955,"initial contact stocks");
    if(t<=3676){let gate=shortGate(s);if(gate){let D=gates[+(t>=451)],key=gate.kind+":"+gate.i;D[key]=(D[key]||0)+1}}
    if(t<3676)grows[+(t>=451)]+=s.g;
    if(t===3676||t===3677){
      let results={};
      for(let k=2;k<=5;k++){
        let actualG=cl.slice(-k).reduce((a,b)=>a+b,0),n=0,maxReject=-1;
        for(let bits=0;bits<(1<<k);bits++){
          let calendar=Array.from({length:k},(_,i)=>(bits>>i)&1);
          if(calendar.reduce((a,b)=>a+b,0)<=actualG)continue;
          let i=prefixInverse(q,calendar);n++;maxReject=Math.max(maxReject,i);
        }
        results[k]={actualG,moreGrowthCalendars:n,maxReject};
      }
      depths[t]=results;
      if(t===3676){contact={width:d.length,m:q.length,c,head:q.slice(0,8),g:s.g,stock18:run(q,1656,18),stock0:run(q,q.length-1,0)};A(contact.stock18[2]===4&&contact.stock0[2]===4,"contact lengths")}
      else extra={width:d.length,c,head:q.slice(0,8)};
    }
    cl.push(s.g);q=s.q;c=s.c;d=actual;
  }
  A(eq(grows,[113,1302]),"growth counts");
  A(Object.values(gates[0]).reduce((a,b)=>a+b,0)===113,"first alias count");
  A(Object.values(gates[1]).reduce((a,b)=>a+b,0)===198,"contact alias count");
  A(minimumZero===4,"terminal reserve");
  return {scope:"All u,e >= 0, source width 6868+2(u+e); actual nonpal through 3677 inclusive; no one-step shorter numerical aliases through 3676 inclusive. No all-time existence.",root:{GRejectIndex:4,FRejectIndexBase:546,firstPumpCut:60,secondPumpCutBase:1349},grows,gates,minimumZero,contact,extra,depths,distinctPhaseSignatures:phaseSignatures.size};
}
console.log(JSON.stringify(verify(seed),null,2));
