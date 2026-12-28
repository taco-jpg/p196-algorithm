function review(I){
 const {H,U}=new Function(I.hashAndParser+";return{H,U};")();
 const checks=[],calls=[],derived=[],failures=[];
 const norm=s=>s.replace(/\s+/g,"");
 const add=(group,name,pass,evidence)=>{const row={group,name,pass:!!pass,evidence};checks.push(row);if(!pass)failures.push(row);};
 const require=(group,name,pass,evidence)=>{add(group,name,pass,evidence);if(!pass)throw Error(name);};
 const src=Object.fromEntries(Object.entries(I.artifacts).map(([k,x])=>[k,x.raw]));
 function bare(s,name,kind="theorem"){
  const g=U.signature(s,name,kind),rest=s.slice(g.end+2),m=/\n(?:(?:private )?(?:theorem|def|structure)\b|#print\b|end\b|\/--|\/-!)/.exec(rest);
  return{sig:g,body:rest.slice(0,m?m.index:rest.length).trim()};
 }
 function top(s){
  const positions=[],stack=[],cl={")":"(","]":"[","}":"{","⟩":"⟨"};
  for(let i=0;i<s.length;i++){
   const c=s[i];if("([{⟨".includes(c))stack.push(c);
   else if(")]}⟩".includes(c)){if(stack.pop()!==cl[c])throw Error("Bracket at "+i);}
   else if(!stack.length)positions.push([i,c]);
  }if(stack.length)throw Error("Unclosed bracket");return positions;
 }
 function strip(s){
  s=s.trim();while(s.startsWith("(")&&s.endsWith(")")){
   let depth=0,end=-1;for(let i=0;i<s.length;i++){if(s[i]==="(")depth++;if(s[i]===")"&&--depth===0){end=i;break;}}
   if(end!==s.length-1)break;s=s.slice(1,-1).trim();
  }return s;
 }
 function prop(s){
  s=strip(s);const t=top(s);
  if(s.startsWith("∃")||s.startsWith("∀")){
   const c=t.find(x=>x[1]===",");if(!c)throw Error("Quantifier comma");
   return{op:s[0],binder:norm(s.slice(1,c[0])),body:prop(s.slice(c[0]+1))};
  }
  const scope=t.find(x=>x[1]==="∃"||x[1]==="∀"),limit=scope?scope[0]:s.length;
  for(const op of["→","∨","∧"]){const p=t.find(x=>x[1]===op&&x[0]<limit);if(p)return{op,left:prop(s.slice(0,p[0])),right:prop(s.slice(p[0]+1))};}
  return{op:"atom",text:norm(s)};
 }
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const conjunction=a=>a.op==="∧"?[a.left,...conjunction(a.right)]:[a];
 function slotList(g){const r=[];for(const s of g.groups){const j=s.indexOf(":");for(const name of s.slice(1,j).trim().split(/\s+/))r.push({name,type:s.slice(j+1,-1).trim()});}return r;}
 function token(s,pos){
  while(pos<s.length&&/\s/.test(s[pos]))pos++;const start=pos,cl={"(":")","[":"]","{":"}","⟨":"⟩"};
  if(cl[s[pos]]){const stack=[cl[s[pos++]]];while(stack.length&&pos<s.length){const c=s[pos++];if(cl[c])stack.push(cl[c]);else if(c===stack[stack.length-1])stack.pop();}if(stack.length)throw Error("Argument group");return{value:s.slice(start,pos),end:pos};}
  const m=/^[A-Za-z0-9_][A-Za-z0-9_'.]*/.exec(s.slice(pos));if(!m)throw Error("Argument token: "+s.slice(pos,pos+80));return{value:m[0],end:pos+m[0].length};
 }
 function actualArgs(s,anchor,n,occurrence=0){
  let at=-1;for(let i=0;i<=occurrence;i++)at=s.indexOf(anchor,at+1);
  if(at<0)throw Error("Call anchor absent "+anchor);
  let pos=at+anchor.length;const r=[];for(let i=0;i<n;i++){const q=token(s,pos);r.push(q.value);pos=q.end;}return r;
 }

 function flat(s){s=strip(s);const ts=top(s);if(ts.some(x=>x[1]==="→"||x[1]==="∨"))return[s];const p=ts.find(x=>x[1]==="∧");return p?[s.slice(0,p[0]).trim(),...flat(s.slice(p[0]+1))]:[s];}
 function cut(s,op){s=strip(s);const p=top(s).find(x=>x[1]===op);if(!p)throw Error("Missing "+op+": "+s);return[s.slice(0,p[0]).trim(),s.slice(p[0]+1).trim()];}
 function slots(g){return slotList(g);}
 function expr(s){
  const ts=s.match(/[A-Za-z_][A-Za-z0-9_'.]*|[0-9]+|[()+*\-]/g)||[];
  if(ts.join("")!==s.replace(/\s+/g,""))throw Error("Expression token "+s);
  let p=0;
  const start=t=>t==="("||/^[A-Za-z_0-9]/.test(t||"");
  function atom(){const t=ts[p++];if(t==="("){const x=sum();if(ts[p++]!==")")throw Error("Expression close");return x;}if(/^[0-9]+$/.test(t||""))return["num",Number(t)];if(/^[A-Za-z_]/.test(t||""))return["id",t];throw Error("Expression atom "+t);}
  function app(){let a=atom();const a2=[];while(start(ts[p]))a2.push(atom());return a2.length?["app",a,...a2]:a;}
  function mul(){let a=app();while(ts[p]==="*"){p++;a=["*",a,app()];}return a;}
  function sum(){let a=mul();while(ts[p]==="+"||ts[p]==="-"){const o=ts[p++];a=[o,a,mul()];}return a;}
  const a=sum();if(p!==ts.length)throw Error("Expression tail "+s);return a;
 }
 function ne(a){
  if(a[0]==="id"||a[0]==="num")return a;
  const z=[a[0],...a.slice(1).map(ne)];
  if(z[0]==="app"&&z[1][0]==="id"&&z[1][1]==="backCarry"&&z.length===5)
   return ne(["app",["id","carry"],z[2],["-",z[3],z[4]]]);
  if(z[0]==="+"||z[0]==="-"||z[0]==="*"){
   const l=z[1],r=z[2],ln=l[0]==="num",rn=r[0]==="num";
   if(ln&&rn)return["num",z[0]==="+"?l[1]+r[1]:z[0]==="*"?l[1]*r[1]:Math.max(0,l[1]-r[1])];
   if(z[0]==="+"&&rn&&r[1]===0)return l;
   if(z[0]==="+"&&ln&&l[1]===0)return r;
   if(z[0]==="*"&&((ln&&l[1]===0)||(rn&&r[1]===0)))return["num",0];
   if(z[0]==="*"&&ln&&l[1]===1)return r;
   if(z[0]==="*"&&rn&&r[1]===1)return l;
   if(z[0]==="-"&&rn&&r[1]===0)return l;
  }return z;
 }
 function cp(s){
  s=strip(s);const t=top(s);
  for(const op of["→","∨","∧"]){const q=t.find(x=>x[1]===op);if(q)return[op,cp(s.slice(0,q[0])),cp(s.slice(q[0]+1))];}
  const q=t.find(x=>["≤","<","=","≠"].includes(x[1]));
  return q?[q[1],ne(expr(s.slice(0,q[0]))),ne(expr(s.slice(q[0]+1)))]:ne(expr(s));
 }
 const typeEq=(a,b)=>eq(cp(a),cp(b));
 function subst(s,m){return U.replaceNames(s,m);}
 function rewrite(s,from,to){return s.replace(new RegExp(U.esc(from).replace(/\s+/g,"\\s+"),"g"),to);}
 const s=src.source,a=src.audit;
 for(const[k,x]of Object.entries(I.artifacts)){
  const p=H.textPin(x.raw);add("identity","Whole "+k,["bytes","sha256","git_blob"].every(z=>p[z]===x.pin[z]),p);
 }
 const g=U.signature(s,I.endpoint),ag=U.signature(a,"","example");
 add("interface","Exact17 caller order",eq(g.names,I.expectedNames),g.names);
 add("interface","One exact public result",g.names.length===17&&(s.match(/^theorem /gm)||[]).length===1,g.source_type);
 add("audit","Whole applied audit type",norm(g.source_type)===norm(ag.source_type),ag.source_type);
 add("audit","Exact17 applied operands",norm(bare(a,"","example").body)===norm("by\n  exact "+I.module+"."+I.endpoint+" "+I.expectedNames.join(" ")),bare(a,"","example").body);
 add("audit","One fully qualified axiom query",(a.match(/^#print axioms /gm)||[]).length===1&&a.includes("#print axioms "+I.module+"."+I.endpoint),null);
 add("source","Exact import cone",s.split("\n")[0]==="import P196.Direct196Nongrowth.NongrowingOneZeroReflectedBounds"&&src.supplierSource.split("\n")[0]==="import P196.Foundations.LychrelDigitSums",null);
 add("source","Explicit lexical scopes",s.includes("open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization")&&a.includes("open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization"),null);
 add("source","No holes/custom axioms/native",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(s.replace(/\/-[\s\S]*?-\//g,"").replace(/^#print axioms.*$/gm,"")),null);
 const publicSlots=slots(g);
 add("interface","Only strict current-column room",publicSlots.find(x=>x.name==="hi").type==="i < L"&&!g.binderText.includes("i + 1 < L"),null);
 add("interface","Exact current low100",typeEq(publicSlots.find(x=>x.name==="hLow").type,"carry u i = 1 ∧ carry v i = 0 ∧ carry r i = 0"),null);
 add("interface","Exact reflected011",typeEq(publicSlots.find(x=>x.name==="hReflected").type,"carry u (L-i) = 0 ∧ carry v (L-i) = 1 ∧ carry r (L-i) = 1"),null);
 add("interface","Exact R-output exclusion",typeEq(publicSlots.find(x=>x.name==="hNotNine").type,"nextColumns r L i ≠ 9"),null);
 add("interface","Three nongrowth clocks",["hUNg","hVNg","hRNg"].every((x,i)=>typeEq(publicSlots.find(y=>y.name===x).type,"carry "+["u","v","r"][i]+" L = 0")),null);
 for(const name of["back_bit","nongrowing_balance","column_constraints"]){
  const b=bare(s,name),d=bare(src.supplierSource,name);
  add("reuse","Literal complete helper "+name,b.sig.source_type===d.sig.source_type&&b.body===d.body,{source:b.sig.source_type,bodyPin:H.textPin(b.body)});
 }
 add("reuse","Existing full15 peer bound",JSON.parse(src.supplierPeer).checks===18&&JSON.parse(src.supplierReport).source.git_blob===I.artifacts.supplierSource.pin.git_blob&&JSON.parse(src.supplierReport).comparisons===1,null);
 add("provider","backCarry exact physical definition",norm(bare(src.foundation,"backCarry","def").body)===norm("carry q (L - i)"),null);
 for(const x of I.spans)add("proof","Exact proof span "+x.id,s.includes(x.text),x.text);
 const env=Object.fromEntries(publicSlots.map(x=>[x.name,x.type]));
 function project(name){
  if(env[name])return env[name];
  const parts=name.split("."),base=parts.shift();if(!env[base])throw Error("Unbound argument "+name);
  let t=env[base];for(const p of parts){const c=cut(t,"∧");if(p!=="1"&&p!=="2")throw Error("Projection "+name);t=c[Number(p)-1];}return t;
 }
 function infer(arg){
  const z=strip(arg);if(env[z])return env[z];if(/^[A-Za-z_][A-Za-z0-9_]*(?:\.[12])+$/.test(z))return project(z);
  const e=ne(expr(z));if(e[0]==="num")return"Nat";
  if(e[0]==="app"&&e[1][0]==="id"&&["u","v","r","carry","nextColumns","backCarry"].includes(e[1][1]))return"Nat";
  throw Error("No argument type "+arg);
 }
 function apply(c){
  const sig=U.signature(src[c.provider],c.name),ps=slots(sig);
  const rest=actualArgs(s,c.anchor,c.args.length-(c.consumed||[]).length),actual=(c.consumed||[]).concat(rest);
  require("calls",c.id+" exact argument sequence",eq(actual,c.args),actual);
  require("calls",c.id+" full provider arity",ps.length===actual.length,{arity:ps.length,type:sig.source_type});
  const map={},bindings=[];
  for(let n=0;n<actual.length;n++){
   const required=subst(ps[n].type,map),supplied=infer(actual[n]);
   add("typed operands",c.id+" argument "+(n+1),typeEq(required,supplied),{binder:ps[n].name,argument:actual[n],required,supplied});
   bindings.push({binder:ps[n].name,argument:actual[n],required,supplied});map[ps[n].name]=actual[n];
  }
  env[c.id]=subst(sig.returnType,map);calls.push({id:c.id,name:c.name,provider:I.artifacts[c.provider].pin,bindings,result:env[c.id]});return env[c.id];
 }
 const parentSig=U.signature(src.supplierSource,"nongrowing_one_zero_reflected_bounds"),parentSlots=slots(parentSig);
 const refType=publicSlots.find(x=>x.name==="hReflected").type,refs=flat(refType);
 const parentRef=parentSlots.at(-1).type,[refLeft]=cut(parentRef,"∨");
 add("projection","Parent first reflected alternative",eq(flat(refLeft).map(cp),refs.slice(0,2).map(cp)),{parent:refLeft,selected:refs.slice(0,2)});
 env["Or.inl ⟨hReflected.1, hReflected.2.1⟩"]=parentRef;
 for(const c of I.calls){
  if(c.id==="hRHigh"){
   env.hRBLo=rewrite(env.hRBLo,"backCarry r L i","1");
   env.hREq=rewrite(rewrite(env.hREq,"carry r i","0"),"backCarry r L i","1");
  }
  if(c.id==="hUN"){
   env.hUEight="u i ≤ 8";
   const aParts=flat(env.hA);
   ["hUB","hVB","hUNine","hVNine","hUEq","hVEq","hUNinePorts"].forEach((n,k)=>env[n]=aParts[k]);
   add("projection","Seven first-parent fields",aParts.length===7&&typeEq(env.hUNine,"u i ≤ 9"),aParts);
   const implication=cut(env.hUNinePorts,"→"),conj=flat(implication[1]);
   add("projection","U9 antecedent and sixth R9 field",typeEq(implication[0],"u i = 9")&&conj.length===8&&typeEq(conj[5],"r i = 9"),{antecedent:implication[0],fields:conj});
   add("arithmetic leaf","R>=10 excludes parent U9",typeEq(env.hRHigh,"10 ≤ r i")&&typeEq(conj[5],"r i = 9"),{premises:[env.hRHigh,conj[5]],consequence:"False"});
   add("arithmetic leaf","U<=9 and U!=9 yield U<=8",typeEq(env.hUNine,"u i ≤ 9"),{premises:["u i ≤ 9","u i ≠ 9"],result:env.hUEight,integerRule:"Successor discreteness"});
  }
  if(c.id==="hUSeven")env.hUFinal=rewrite(env.hUEq,"carry u (i + 1)","0");
  const r=apply(c);
  if(c.id==="hParent"){const p=flat(r);add("projection","Parent full disjunction at .2.2",p.length===3&&top(strip(p[2])).some(x=>x[1]==="∨"),p);[env.hA,env.hB]=cut(p[2],"∨");}
  if(c.id.startsWith("cols")){
   const q=c.id.slice(4),Q=q.toUpperCase(),ns=["h"+Q+"Bound","h"+Q+"LBit","h"+Q+"NBit","h"+Q+"BBit","h"+Q+"ABit","h"+Q+"Lo","h"+Q+"Hi","h"+Q+"BLo","h"+Q+"BHi"],fs=flat(r);
   require("projection",c.id+" nine constraint fields",fs.length===9,fs);
   ns.forEach((n,i)=>env[n]=fs[i]);
   add("projection",c.id+" exact destructuring",s.includes("⟨"+ns.join(", ")+"⟩"),ns);
   for(const n of["h"+Q+"Lo","h"+Q+"Hi"])env[n]=rewrite(env[n],"carry "+q+" i",q==="u"?"1":"0");
  }
 }
 env.hRFinal=rewrite(env.hREq,"carry r (i + 1)","1");
 env.hVFinal=rewrite(env.hVEq,"carry v (i + 1)","1");
 const finalNames=["hUSeven","hUEight","hVHigh.1","hRHigh","hUN","hVHigh.2","hRN","hUFinal","hVFinal","hRFinal"],finalFields=flat(g.returnType);
 require("result","Ten result fields",finalFields.length===10,finalFields);
 finalNames.forEach((n,i)=>add("result","Exact returned field "+(i+1),typeEq(project(n),finalFields[i]),{proof:n,supplied:project(n),required:finalFields[i]}));
 add("projection","Second parent branch contradicts same U reflected bit",typeEq(flat(env.hB)[0],"carry u (L-i) = 1")&&typeEq(refs[0],"carry u (L-i) = 0"),{left:flat(env.hB)[0],right:refs[0]});
 add("result","Following reflected bits remain symbolic",[...g.returnType.matchAll(/carry ([uvr]) \(L - \(i \+ 1\)\)/g)].map(x=>x[1]).join("")==="uvr"&&!/carry [uvr] \(L - \(i \+ 1\)\) = [01]/.test(g.returnType),g.returnType);
 function vector(ast,vars){
  const z=Array(vars.length+1).fill(0);
  if(ast[0]==="num"){z[z.length-1]=ast[1];return z;}
  if(ast[0]==="id"){const i=vars.indexOf(ast[1]);if(i<0)throw Error("Scalar variable "+ast[1]);z[i]=1;return z;}
  const a=vector(ast[1],vars),b=vector(ast[2],vars);
  if(ast[0]==="+"||ast[0]==="-")return a.map((x,i)=>x+(ast[0]==="+"?1:-1)*b[i]);
  if(ast[0]==="*"){
   if(a.slice(0,-1).every(x=>x===0))return b.map(x=>x*a.at(-1));
   if(b.slice(0,-1).every(x=>x===0))return a.map(x=>x*b.at(-1));
  }throw Error("Non-affine contract");
 }
 function rel(s,vars){
  const p=top(s).find(x=>["≤","<","=","≠"].includes(x[1]));if(!p)throw Error("Scalar relation");
  return{op:p[1],left:vector(expr(s.slice(0,p[0])),vars),right:vector(expr(s.slice(p[0]+1)),vars)};
 }
 const minus=(a,b)=>a.map((x,i)=>x-b[i]),off=(a,c)=>a.map((x,i)=>x+(i===a.length-1?c:0));
 function dnf(r,neg=false){
  let o=r.op;if(neg)o=({"≤":">","<":"≥","=":"≠","≠":"="})[o];
  const a=minus(r.right,r.left),b=minus(r.left,r.right);
  if(o==="≤")return[[a]];if(o==="<")return[[off(a,-1)]];if(o===">")return[[off(b,-1)]];if(o==="≥")return[[b]];
  if(o==="=")return[[a,b]];if(o==="≠")return[[off(a,-1)],[off(b,-1)]];
  throw Error("Scalar relation op");
 }
 const gcd=(a,b)=>b===0?Math.abs(a):gcd(b,a%b);
 function normal(v){let d=0;for(const x of v.slice(0,-1))d=gcd(d,x);if(d<=1)return v.slice();return v.map((x,i)=>i===v.length-1?Math.floor(x/d):x/d);}
 function prove(rows,vars){
  const nodes=[];let contradiction=null;
  function node(raw,reason){
   if(raw.some(x=>!Number.isSafeInteger(x)||Math.abs(x)>2**46))throw Error("Exact affine size guard");
   const v=normal(raw),id=nodes.length;nodes.push({id,raw,normalized:v,reason});
   if(v.slice(0,-1).every(x=>x===0)&&v.at(-1)<0)contradiction=id;
   return{id,v};
  }
  let active=rows.map((x,i)=>node(x,{kind:"premise",index:i}));
  function prune(rs){const map=new Map();for(const r of rs){if(r.v.slice(0,-1).every(x=>x===0))continue;const k=r.v.slice(0,-1).join(",");if(!map.has(k)||map.get(k).v.at(-1)>r.v.at(-1))map.set(k,r);}return[...map.values()];}
  active=prune(active);const remaining=new Set(vars.map((_,i)=>i));
  while(contradiction===null&&remaining.size){
   let pick=null,cost=Infinity;for(const i of remaining){const p=active.filter(x=>x.v[i]>0).length,n=active.filter(x=>x.v[i]<0).length;if(p*n<cost){cost=p*n;pick=i;}}
   if(cost>10000)throw Error("Affine pair guard");remaining.delete(pick);
   const pos=active.filter(x=>x.v[pick]>0),neg=active.filter(x=>x.v[pick]<0),next=active.filter(x=>x.v[pick]===0);
   outer:for(const p of pos)for(const n of neg){const a=-n.v[pick],b=p.v[pick],raw=p.v.map((x,i)=>a*x+b*n.v[i]);next.push(node(raw,{kind:"combine",left:p.id,right:n.id,leftScale:a,rightScale:b,variable:vars[pick]}));if(contradiction!==null)break outer;}
   active=prune(next);
  }
  let valid=true;for(const n of nodes){
   const r=n.reason,raw=r.kind==="premise"?rows[r.index]:nodes[r.left].normalized.map((x,i)=>r.leftScale*x+r.rightScale*nodes[r.right].normalized[i]);
   if(!eq(raw,n.raw)||!eq(normal(raw),n.normalized)||(r.kind==="combine"&&(r.leftScale<0||r.rightScale<0)))valid=false;
  }
  const root=contradiction===null?null:nodes[contradiction].normalized;
  return{pass:valid&&root!==null&&root.slice(0,-1).every(x=>x===0)&&root.at(-1)<0,variables:vars,rows,nodes,contradiction,certificateVerified:valid};
 }
 const scalarResults=[];
 for(const c of I.scalarContracts){
  const sig=U.signature(s,c.name),ps=slots(sig),data=ps.filter(x=>x.type==="Nat"),hyps=ps.filter(x=>x.type!=="Nat");
  require("scalar API",c.name+" exact complete contract",norm(sig.source_type)===norm(c.type),sig.source_type);
  add("scalar API",c.name+" exact Nat variables",eq(data.map(x=>x.name),c.parameters),data);
  add("scalar API",c.name+" exact premises",eq(hyps.map(x=>norm(x.type)),c.premises.map(norm)),hyps);
  add("scalar API",c.name+" exact conjunctive goals",eq(flat(sig.returnType).map(norm),c.goals.map(norm)),flat(sig.returnType));
  const vars=c.parameters;let branches=[vars.map((_,i)=>Array(vars.length+1).fill(0).map((__,j)=>i===j?1:0))];
  for(const h of c.premises){const alts=dnf(rel(h,vars));branches=branches.flatMap(b=>alts.map(a=>b.concat(a)));}
  const cases=[];
  for(const goal of c.goals)for(const neg of dnf(rel(goal,vars),true))for(const b of branches){
   const r=prove(b.concat(neg),vars);cases.push({goal,negated:neg,...r});
   add("new universal arithmetic",c.name+" counterexample clause "+cases.length,r.pass,{goal,inequalities:r.rows.length,certificateNodes:r.nodes.length,contradiction:r.contradiction,certificateVerified:r.certificateVerified});
  }
  scalarResults.push({name:c.name,contract:sig.source_type,cases});
 }
 add("execution","Only five new universal contracts",scalarResults.length===5,null);
 return{schema:"reviewer387-reflected011-high-exit-report-v1",status:failures.length?"SOURCE_REVIEW_FAIL":"SOURCE_REVIEW_PASS_UNCOMPILED",source:I.artifacts.source.pin,audit:I.artifacts.audit.pin,checks,findings:I.findings,calls,scalarResults,failures,summary:{checks:checks.length,findings:I.findings.length,fullArity:g.names.length,resultFields:finalFields.length,sourceCalls:calls.length,typedSourceOperands:calls.reduce((n,c)=>n+c.bindings.length,0),auditOperands:17,newScalarContracts:scalarResults.length,counterexampleClauses:scalarResults.reduce((n,x)=>n+x.cases.length,0),certificateNodes:scalarResults.flatMap(x=>x.cases).reduce((n,x)=>n+x.nodes.length,0),comparisons:1,sourceEdits:0,auditEdits:0,oldProofReplays:0,native:null},qualifications:{parent15:"Reuse exact source55366 and Root18/10 source review; uncompiled.",sourceOnly:true,freeFollowingReflectedBits:true,actualGlobalClosure:false,independence:"387 independently reviews388's new local source and new scalar contracts; parent proofs are reused without replay."}};
}
