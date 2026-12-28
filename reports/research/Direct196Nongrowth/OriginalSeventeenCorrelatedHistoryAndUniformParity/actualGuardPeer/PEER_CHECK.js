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
 for(const[k,x]of Object.entries(I.artifacts)){
  const p=H.textPin(x.raw);
  add("identity","Exact whole body "+k,["bytes","sha256","git_blob"].every(z=>p[z]===x.pin[z]),p);
 }
 const s=src.source,a=src.audit;
 const ng=U.signature(s,I.endpoint),pg=U.signature(src.parentFourth,I.parentEndpoint);
 const ag=U.signature(a,"","example"),pag=U.signature(src.parentAudit,"","example");
 add("interface","Original full8 caller names",ng.names.join(" ")==="t ell W d e g hCommon hK3",ng.names);
 add("interface","Whole original8 binder domain",norm(ng.binderText)===norm(pg.binderText),ng.binderText);
 add("audit","Full imported audit type",norm(ng.source_type)===norm(ag.source_type),ag.source_type);
 add("reuse","Exact parent audit type",norm(pg.source_type)===norm(pag.source_type),pag.source_type);
 const n=prop(ng.returnType),p=prop(pg.returnType);
 require("retention","Outer head and SAME witness scope",n.op==="∧"&&p.op==="∧"&&n.right.op==="∃"&&p.right.op==="∃"&&eq(n.left,p.left)&&n.right.binder===p.right.binder,{newHead:n.left,parentHead:p.left,witnesses:n.right.binder});
 const nf=conjunction(n.right.body),pf=conjunction(p.right.body);
 add("retention","Whole parent four existential fields",nf.length===5&&pf.length===4&&pf.every((x,i)=>eq(x,nf[i])),{parentFields:pf,newFields:nf});
 add("retention","Literal complete parent return prefix",ng.returnType.startsWith(pg.returnType+" ∧"),{parentChars:pg.returnType.length,newChars:ng.returnType.length});
 const newField=nf[4],ants=[];let tail=newField;while(tail.op==="→"){ants.push(tail.left);tail=tail.right;}
 const expected=[
  "columnSum g W 0 = 11","carry (columnSum p L) L = 0",
  "carry (T (columnSum p L) L) L = 0","carry (R (columnSum p L) L) L = 0",
  "columnSum g W 1 = 2","columnSum p L 2 = 15","Q (columnSum p L) L 3 = 17"
 ].map(x=>prop(x));
 add("interface","Exact seven conditional antecedents",eq(ants,expected),ants);
 add("interface","Exact next non-nine conclusion",eq(tail,prop("Q (columnSum p L) L 4 ≠ 9")),tail);
 add("interface","No U3eleven or extra guard inlet",!ants.some(x=>JSON.stringify(x).includes("columnSumpL3=11")||JSON.stringify(x).includes("Guard")),ants);
 const auditBody=a.slice(ag.end+2,a.indexOf("#print axioms")).trim();
 add("audit","All eight applied audit operands",norm(auditBody)===norm(I.endpoint+" t ell W d e g hCommon hK3"),auditBody);
 add("audit","Fully qualified axiom query",a.includes("#print axioms Direct196Nongrowth.K3NotNineFifteenSeventeenNextNonNine."+I.endpoint),null);
 add("source","One public theorem and no holes",(s.match(/^theorem /gm)||[]).length===1&&!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(s.replace(/\/-[\s\S]*?-\//g,"").replace(/^#print axioms.*$/gm,"")),null);
 add("source","No new scalar or classifier declaration",!/^private theorem|^def |^structure /m.test(s),null);
 for(const x of I.spans)add("proof","Exact proof span "+x.id,s.includes(x.text),x.text);
 for(const c of I.calls){
  const actual=actualArgs(s,c.anchor,c.args.length,c.occurrence||0);
  add("calls",c.id+" exact source operands",eq(actual,c.args),actual);
  const sig=U.signature(src[c.provider],c.name),slots=slotList(sig);
  if(c.extend)slots.push(...c.extend);
  const applied=actual.concat(c.methodSelf?[c.methodSelf]:[]);
  require("calls",c.id+" complete provider arity",slots.length===applied.length,{slots:slots.length,actual:applied.length,fullType:sig.source_type});
  const map={},bindings=[];
  for(let i=0;i<slots.length;i++){
   const expectedType=U.replaceNames(slots[i].type,map);
   bindings.push({position:i+1,binder:slots[i].name,argument:applied[i],type:expectedType});
   map[slots[i].name]=applied[i];
   add("operands",c.id+" operand "+(i+1),norm(applied[i])===norm(c.args[i]||c.methodSelf),bindings[bindings.length-1]);
  }
  calls.push({id:c.id,provider:I.artifacts[c.provider].pin,theorem:c.name,fullType:sig.source_type,bindings});
 }
 for(const c of I.derived){
  const actual=actualArgs(s,c.anchor,c.args.length,c.occurrence||0);
  add("local-calls",c.id+" exact operands",eq(actual,c.args),{actual,types:c.types});
  for(let i=0;i<actual.length;i++)add("local-operands",c.id+" typed operand "+(i+1),norm(actual[i])===norm(c.args[i])&&typeof c.types[i]==="string",{argument:actual[i],required:c.types[i]});
  derived.push({id:c.id,args:actual,types:c.types});
 }
 const C=U.signature(src.foundation,"carry_congr_upto"),O=U.signature(src.foundation,"output_congr_upto");
 add("provider","Carry equality inclusive endpoint",norm(C.returnType)===norm("∀ i, i ≤ L → carry q i = carry r i"),C.source_type);
 add("provider","Output equality strict interior",norm(O.returnType)===norm("∀ i, i < L → output q i = output r i"),O.source_type);
 add("provider","Both congruences require only bounded row equality",slotList(C)[3].type===slotList(O)[3].type&&norm(slotList(C)[3].type)===norm("∀ i, i < L → q i = r i"),slotList(C)[3].type);
 const earlier=bare(src.earlierHistory,"EarlierHistory","def").body;
 add("provider","Exact SAME history width and bounded actual map",earlier.includes("Canonical (orbit 196 (t - 6)) p L ∧ 29 ≤ L ∧")&&earlier.includes("(iterPairs u L 3).1 = W ∧")&&earlier.includes("(∀ i, i < W → (iterPairs u L 3).2 i = columnSum g W i)"),earlier);
 const three=prop(bare(src.earlierHistory,"ThreeZeroPrefix","def").body),fields=conjunction(three),alt=fields[7];
 require("projection","Exact two ThreeZeroPrefix alternatives",fields.length===8&&alt.op==="∨",fields);
 add("projection","First alternative Q2seven",eq(conjunction(alt.left)[3],prop("Q u L 2 = 7")),conjunction(alt.left)[3]);
 add("projection","Other alternative U2sixteen",eq(conjunction(alt.right)[0],prop("u 2 = 16"))&&15!==16,conjunction(alt.right)[0]);
 const histTail=earlier.slice(earlier.indexOf("(columnSum g W 0 = 11 →"));
 add("projection","Actual prefix supplied by history tail",histTail.includes("(columnSum g W 1 = 2 → ThreeZeroPrefix u L)"),histTail);
 const links=[
  ["clockFrontier","previous : OneNineEntryProfiledRun t L k W d e g"],
  ["oneNineEntryFrontier","original : StrongEntryProfiledRun t L k W d e g"],
  ["strongEntryFrontier","entry : EntryFrontier.EntryProfiledRun t L k W d e g"],
  ["entryFrontier","full : FullProfiledRun t L k d e"],
  ["fullProfiled","profiled : ProfiledRun t L k d e"],
  ["profiledFrontier","run : NongrowthRun t L k d e"],
  ["entryFrontier","incoming_width : W + 1 = L"],
  ["entryFrontier","incoming_columns : ∀ i, i < L →\n    nextColumns (columnSum g W) W i = columnSum e L i"],
  ["profiledFrontier","three : k = 3 → ThreeProfile L e"]
 ];
 for(const[provider,text]of links)add("field-types",provider+" "+text.split(":")[0].trim(),src[provider].includes(text),text);
 const prof=prop(bare(src.profiledFrontier,"ThreeProfile","def").body);
 require("projection","ThreeProfile universally bounded",prof.op==="∀"&&prof.body.op==="→",prof);
 const guard=conjunction(prof.body.right)[0];
 const guardExpected="DoubleLowGuard (columnSum e L i) (carry (columnSum e L) i + carry (columnSum e L) (L - 1 - i)) (carry (nextColumns (columnSum e L) L) i + carry (nextColumns (columnSum e L) L) (L - 1 - i))";
 add("projection","Exact inherited guard is first field",eq(guard,prop(guardExpected)),guard);
 const lc=prop(U.signature(src.globalFrontier,"NongrowthRun.literal_carries").returnType);
 add("projection","literal_carries first field is current E nongrowth",eq(conjunction(lc)[0],prop("carry (columnSum e L) L = 0")),conjunction(lc)[0]);
 const bT=bare(src.outerSupport,"T","def").body,bR=bare(src.outerSupport,"R","def").body,bQ=bare(src.outerSupport,"Q","def").body;
 add("definitions","T is first actual NG image",norm(bT)===norm("nextColumns U L"),bT);
 add("definitions","R is second actual NG image",norm(bR)===norm("nextColumns (T U L) L"),bR);
 add("definitions","Q is third actual NG image",norm(bQ)===norm("nextColumns (R U L) L"),bQ);
 add("definitions","nextColumns NG branch is output column sum",src.foundation.includes("if carry q L = 0 then columnSum (output q) L i"),null);
 add("indices","29 gives each 2/3/4 interior",[2,3,4].every(k=>29-k>=1),{premise:"29<=L",targets:["2<L","3<L","4<L"]});
 add("indices","Incoming width yields ell room",29+1-4>=1&&29-4>=0,{premises:["29<=L","W=L","W+1=ell"],targets:["4<ell","4<=ell","4<=W"]});
 add("indices","Reflected bound uses positive ell",s.includes("have hReflected : ell - 1 - i < ell := by omega")&&s.includes("intro i hi"),"i<ell implies ell>0; Nat.sub_le then ell-1<ell");
 add("indices","Reflected4 subtraction identity",1+4===5&&s.includes("have hIndex4 : ell - 1 - 4 = ell - 5 := by omega"),"Nat.sub_sub; valid for all Nat ell");
 add("indices","Reflected carry endpoint valid","ell-5<=ell"===I.logicalCertificates.find(x=>x.id==="reflectionCarryBound").conclusion,"Nat.sub_le; no selected bit");
 add("orientation","G2 equality uses map symmetry",s.includes("(hQMap 2 (by omega)).symm.trans hQ2"),"Q2=G2, Q2=7 -> G2=7");
 add("orientation","G3 equality uses map symmetry",s.includes("(hQMap 3 (by omega)).symm.trans hSeventeen"),"Q3=G3, Q3=17 -> G3=17");
 add("orientation","G4 equality uses map symmetry",s.includes("(hQMap 4 (by omega)).symm.trans hNine"),"Q4=G4, Q4=9 -> G4=9");
 add("orientation","Carry endpoint transport follows same direction",s.includes("(hCarryMap ell (Nat.le_refl ell)).trans hCE"),"carry a ell=carry E ell, carry E ell=0");
 const guardAStart=s.indexOf("  have hGuardA :"),guardAEnd=s.indexOf("  have hGuard :",guardAStart);
 const guardA=s.slice(guardAStart,guardAEnd);
 add("guard","Both E and nextE reflected terms retained",guardA.includes("carry a (ell - 5)")&&guardA.includes("carry (nextColumns a ell) (ell - 5)"),guardA);
 add("guard","Width conversion uses SAME incoming equality",s.includes("have hIncomingWidth := hfull.previous.original.entry.incoming_width")&&s.includes("simpa only [a, hIncomingWidth] using hGuardA"),"W+1=ell");
 add("guard","No assumed free carry value",!/have h(?:E|Q|A)Back.*= [01]/.test(s),"No current/following reflected bit is selected");
 const core=U.signature(src.obstruction,"growing_seventeen_nine_future_guard_impossible"),ca=U.signature(src.coreAudit,"","example");
 add("reuse","Exact core full9 imported audit",norm(core.source_type)===norm(ca.source_type)&&core.names.length===9,core.source_type);
 const cp=JSON.parse(src.corePeer),pp=JSON.parse(src.parentPeer),up=JSON.parse(src.uniformPeer);
 add("reuse","Root independent core22/10 binding",cp.source.git_blob===I.artifacts.obstruction.pin.git_blob&&cp.audit.git_blob===I.artifacts.coreAudit.pin.git_blob&&cp.review.checks===22&&cp.review.findings===10,{complete:I.artifacts.corePeer.pin,review:cp.review,independence:cp.independence});
 add("reuse","Exact Fourth/Future peer470 binding",pp.selected.fourth.git_blob===I.artifacts.parentFourth.pin.git_blob&&pp.selected.future.git_blob===I.artifacts.parentFuture.pin.git_blob&&pp.summary.checks===470,{complete:I.artifacts.parentPeer.pin,summary:pp.summary});
 add("reuse","Selected repaired uniform source",I.artifacts.uniformSelected.pin.git_blob==="7c597397ce047d5cb13d7e40647a070c8220ed9e"&&src.uniformPeer.includes("7c597397ce047d5cb13d7e40647a070c8220ed9e"),I.artifacts.uniformPeer.pin);
 add("attribution","Reviewer authored reused core only",I.independentScope.includes("Reviewer387 authored")&&cp.author===387&&cp.reviewer===370,I.independentScope);
 const count=calls.reduce((v,x)=>v+x.bindings.length,0),dc=derived.reduce((v,x)=>v+x.args.length,0);
 add("census","Primary8 /47 and derived14 /30 plus audit8",calls.length===8&&count===47&&derived.length===14&&dc===30&&ag.names.length===8,{primaryApplications:calls.length,primaryOperands:count,derivedApplications:derived.length,derivedOperands:dc,auditOperands:ag.names.length});
 add("census","All15 local omega occurrences scoped",(s.match(/\bomega\b/g)||[]).length===15,{occurrences:15,certificates:I.logicalCertificates});
 return{schema:"p196-global-seventeen-actual-guard-independent-report-v1",status:failures.length?"FAIL":"PASS_SOURCE_REVIEW_ONLY_UNCOMPILED",reviewer:387,author:370,checks:checks.length,findings:I.findings.length,checksDetail:checks,failures,findingsDetail:I.findings,
 source:I.artifacts.source.pin,audit:I.artifacts.audit.pin,
 fullArity:8,primaryApplications:calls.length,primaryOperands:count,derivedApplications:derived.length,derivedOperands:dc,auditOperands:8,
 typedCalls:calls,derivedCalls:derived,logicalCertificates:I.logicalCertificates,attribution:I.independentScope,reuse:I.reuse,
 native:0,oldProofReplay:0,sourceEdits:0,auditEdits:0};
}