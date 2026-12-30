
const U=new Function(INPUTS.type_utilities)(),defs=U.makeDefinitions(INPUTS.definition_inputs);
const rows=[],cases=[];function record(name,pass,detail){rows.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});}
function application(a){const args=[];while(a.k==="app"){args.unshift(a.x);a=a.f;}return{head:a,args};}
function conjuncts(a){return a.k==="op"&&a.op==="∧"?[a.a,...conjuncts(a.b)]:[a];}
const satSub=(a,b)=>a>b?a-b:0n;
const carryCache=new WeakMap(),nextCache=new WeakMap();
function carry(q,n){let a=carryCache.get(q);if(!a){a=[0n];carryCache.set(q,a);}while(BigInt(a.length)<=n){const k=BigInt(a.length-1);a.push((q(k)+a[a.length-1])/10n);}return a[Number(n)];}
function output(q,i){return(q(i)+carry(q,i))%10n;}
function columnSum(d,L){return i=>d(i)+d(satSub(satSub(L,1n),i));}
function nextColumns(q,L){let m=nextCache.get(q);if(!m){m=new Map();nextCache.set(q,m);}const key=String(L);if(m.has(key))return m.get(key);const last=carry(q,L);const width=last===0n?L:L+1n;const digit=last===0n?(i=>output(q,i)):(i=>i<L?output(q,i):last);const r=columnSum(digit,width);m.set(key,r);return r;}
function value(d,L){let n=0n,place=1n;for(let k=0n;k<L;k++){n+=d(k)*place;place*=10n;}return n;}
function step(n){let fuel=n,rest=n,acc=0n;while(fuel>0n&&rest!==0n){fuel--;acc=10n*acc+rest%10n;rest/=10n;}return n+acc;}
function freeIds(a,out=new Set()){if(a.k==="id")out.add(a.v);else if(a.k==="app"){freeIds(a.f,out);freeIds(a.x,out);}else if(a.k==="op"){freeIds(a.a,out);freeIds(a.b,out);}else if(a.k==="∀"||a.k==="∃")freeIds(a.body,out);return out;}
function evaluator(globals,witnesses){
 let used=0,quantified=0;const trace=[];
 function ev(a,env={}){
  if(a.k==="num")return BigInt(a.v);if(a.k==="id"){if(Object.hasOwn(env,a.v))return env[a.v];if(Object.hasOwn(globals,a.v))return globals[a.v];throw Error("unbound "+a.v);}
  if(a.k==="app"){const f=ev(a.f,env);if(typeof f!=="function")throw Error("nonfunction");return f(ev(a.x,env));}
  if(a.k==="op"){
   if(a.op==="∧")return ev(a.a,env)&&ev(a.b,env);if(a.op==="∨")return ev(a.a,env)||ev(a.b,env);if(a.op==="→")return !ev(a.a,env)||ev(a.b,env);
   const x=ev(a.a,env),y=ev(a.b,env);
   switch(a.op){case"=":return x===y;case"≠":return x!==y;case"<":return x<y;case"≤":return x<=y;case">":return x>y;case"≥":return x>=y;case"+":return x+y;case"-":return satSub(x,y);case"*":return x*y;case"/":return y===0n?0n:x/y;case"%":return y===0n?x:x%y;default:throw Error("unknown operator "+a.op);}
  }
  if(a.k==="∃"){if(used>=witnesses.length)throw Error("missing explicit source witness");const w=BigInt(witnesses[used++]);trace.push({kind:"exists",binder:a.v,witness:String(w)});return ev(a.body,{...env,[a.v]:w});}
  if(a.k==="∀"){
   let upper=null,b=a.body;while(b.k==="op"&&b.op==="→"){
    const p=b.a;if(p.k==="op"&&(p.op==="<"||p.op==="≤")&&p.a.k==="id"&&p.a.v===a.v&&!freeIds(p.b).has(a.v)){const bound=ev(p.b,env)+(p.op==="<"?-1n:0n);if(upper===null||bound<upper)upper=bound;}
    b=b.b;
   }
   if(upper===null)throw Error("unbounded universal requires proof reading, never finite sampling");
   trace.push({kind:"bounded_forall",binder:a.v,upper:String(upper)});
   for(let i=0n;i<=upper;i++){quantified++;if(!ev(a.body,{...env,[a.v]:i}))return false;}return true;
  }
  throw Error("unknown AST");
 }
 return{ev,report:()=>({used_witnesses:used,witnesses_expected:witnesses.length,bounded_instances:quantified,trace})};
}
for(const theorem of INPUTS.theorems){
 const literal=U.literalDeclaration(INPUTS.source,theorem),call=application(U.parseLean(literal.result));if(call.head.v!=="CompleteOriginal17FirstExitExample"||call.args.length!==8)throw Error("unexpected endpoint call");
 const [seedA,nextA,dA,pA,uA,wA,lA,bA]=call.args,W=BigInt(wA.v),L=BigInt(lA.v),base=BigInt(bA.v);
 function list(name){const re=new RegExp("def "+name+" \\(i : Nat\\) : Nat :=\\s*\\(\\(\\[([0-9,]+)\\] : List Nat\\)\\.getD i 0\\)");let m=re.exec(INPUTS.source);if(!m){const r2=new RegExp("def "+name+" \\(i : Nat\\) : Nat :=\\s*\\(\\[([0-9,]+)\\] : List Nat\\)\\.getD i 0");m=r2.exec(INPUTS.source);}if(!m)throw Error("missing exact source list "+name);const a=m[1].split(",").map(BigInt);return{array:a,fn:i=>i<BigInt(a.length)?a[Number(i)]:0n};}
 const d=list(dA.v),explicitU=list(uA.v),P=columnSum(d.fn,W),Urow=explicitU.fn,T=nextColumns(Urow,L),R=nextColumns(T,L),Q=nextColumns(R,L);
 record(theorem+" exact p definition is columnSum",INPUTS.source.includes("def "+pA.v+" : Nat → Nat := columnSum "+dA.v+" "+wA.v));
 const env={Nat:undefined,carry:q=>i=>carry(q,i),nextColumns:q=>l=>nextColumns(q,l),columnSum:d=>l=>i=>columnSum(d,l)(i),value:d=>l=>value(d,l),"Lychrel196.step":step,[dA.v]:d.fn,[pA.v]:P,[uA.v]:Urow};
 const expanded=U.expand(U.parseLean(literal.result),defs),terms=conjuncts(expanded);
 record(theorem+" complete ten endpoint conjuncts",terms.length===10);
 const details=[];for(let k=0;k<9;k++){const witness=k===3?[1]:k===7?[Number(base)]:k===8?[5,Number(base)]:[];const E=evaluator(env,witness);const pass=E.ev(terms[k]),report=E.report();record(theorem+" exact closed endpoint component "+k,pass&&report.used_witnesses===witness.length);details.push({component:k,pass,...report});}
 record(theorem+" proof uniqueness obstruction is actual U6≠9",Urow(6n)!==9n);
 const parentNext=nextColumns(P,W);
 record(theorem+" full actual P→U values",Array.from({length:Number(L)},(_,i)=>parentNext(BigInt(i))===Urow(BigInt(i))).every(Boolean));
 record(theorem+" actual P1=18 blocks later predecessor qualification",P(1n)===18n);
 const B=nextColumns(Q,L),C=nextColumns(B,L+1n),D=nextColumns(C,L+1n);
 record(theorem+" exact later carry/width qualification",carry(Q,L)===1n&&carry(B,L+1n)===0n&&carry(C,L+1n)===0n);
 record(theorem+" actual D0=14 violates stronger full26 hsmall",D(0n)===14n);
 cases.push({theorem,seed:seedA.v,next_integer:nextA.v,W:Number(W),L:Number(L),base:Number(base),start:5,finish:5,matched_index:6,P:Array.from({length:Number(W)},(_,i)=>Number(P(BigInt(i)))),U:explicitU.array.map(Number),T:Array.from({length:Number(L)},(_,i)=>Number(T(BigInt(i)))),R:Array.from({length:Number(L)},(_,i)=>Number(R(BigInt(i)))),Q:Array.from({length:Number(L)},(_,i)=>Number(Q(BigInt(i)))),endpoint:{P6:Number(P(6n)),U6:Number(Urow(6n)),T6:Number(T(6n)),R6:Number(R(6n)),Q6:Number(Q(6n)),P1:Number(P(1n)),D0:Number(D(0n))},components:details,unbounded_uniqueness:"Not sampled: independently read the Nat proof first_finish_is_five, using 5≤finish and finish≠5 ⇒6≤finish, contradicting actual U6≠9."});
}
return{schema:"source255-independent-fixed-witness-data-v1",status:"DATA_ONLY_NOT_LEAN",all_pass:rows.every(r=>r.pass),count:rows.length,rows,cases,source_derived_inputs:true,author_evaluator_executed:false,additional_examples:0,native:0,old_suites:0};
