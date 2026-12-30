return function review(I) {
"use strict";
const byPath=Object.fromEntries(I.files.map(f=>[f.path,f]));
const H=new Function(byPath["utilities/hash_library.js"].body)();
const Q=new Function(I.parser.body+"\nreturn {compact,header,argumentsOf,terms,imports,theoremNames};")();
const checks=[],bindings=[];
function check(name,ok,detail){checks.push({name,status:ok?"PASS":"FAIL",...(detail===undefined?{}:{detail})});return ok;}
function eq(a,b){return JSON.stringify(a)===JSON.stringify(b);}
function cmp(a,b){return Q.compact(a)===Q.compact(b);}
function pinOf(p){return {bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob||p.blob||p.sha};}
function verify(body,pin,label){const got=H.pin(body);check(label+" exact UTF8/SHA256/Git",eq(got,pinOf(pin)),{expected:pinOf(pin),actual:got});return got;}
function body(path){if(!byPath[path])throw Error("missing owned input "+path);return byPath[path].body;}
function definition(s,n){const a=s.indexOf("def "+n+" "),b=s.indexOf("\ntheorem ",a);if(a<0||b<0)throw Error("definition boundary "+n);return s.slice(a,b).trim();}
function rhs(d){const n=d.indexOf(":=");if(n<0)throw Error("definition right side");return d.slice(n+2).trim();}
function strip(s){s=s.trim();while(s.startsWith("(")&&s.endsWith(")")){let depth=0,last=-1;for(let i=0;i<s.length;i++){if(s[i]==="(")depth++;else if(s[i]===")")depth--;if(depth===0){last=i;break;}}if(last!==s.length-1)break;s=s.slice(1,-1).trim();}return s;}
function conjunctions(s){s=strip(s);let a=0,d=0,out=[];for(let i=0;i<s.length;i++){if("([{⟨".includes(s[i]))d++;if(")]}⟩".includes(s[i]))d--;if(d===0&&(s[i]==="∀"||s[i]==="∃"))break;if(s[i]==="∧"&&d===0){out.push(s.slice(a,i).trim());a=i+1;}}out.push(s.slice(a).trim());return out;}
function existential(s){s=strip(s);const m=s.match(/^∃\s+([^,]+),\s*([\s\S]*)$/);if(!m)throw Error("existential boundary");return {names:m[1].trim().split(/\s+/),body:m[2].trim()};}
function prints(s,ns){return [...s.matchAll(/^#print axioms ([^\n]+)$/gm)].map(m=>m[1].trim().includes(".")?m[1].trim():ns+"."+m[1].trim());}
function substitute(s,map){return s.replace(/\b[A-Za-z_][A-Za-z_0-9]*\b/g,t=>Object.prototype.hasOwnProperty.call(map,t)?map[t]:t);}
function call(s,name,end){const a=s.indexOf(name);if(a<0)throw Error("call "+name);const b=s.indexOf(end,a+name.length);if(b<0)throw Error("call end "+name);return Q.terms(s.slice(a+name.length,b).trim());}
const E=I.expected, M=JSON.parse(I.subject_packet.body);
verify(I.subject_packet.body,I.subject_packet.pin,"complete author packet");
check("fixed subject packet",I.subject_packet.pin.git_blob==="3f410b0046dbb70d23552013af1b82f4633f6df9");
check("all thirteen author payloads owned",I.files.length===13&&M.paths.length===13);
check("payload paths unique",new Set(I.files.map(x=>x.path)).size===I.files.length);
for(const p of M.paths){const f=byPath[p.path];check("manifest payload present "+p.path,!!f);if(f){check("manifest pin literal "+p.path,eq(pinOf(p),pinOf(f.pin)));verify(f.body,p,p.path);}}
verify(I.parser.body,I.parser.pin,"retained source parser");
check("fixed checksum implementation",byPath["utilities/hash_library.js"].pin.git_blob==="7d7b238906d71611d127b26f82e32e94647fed9b");
const A=JSON.parse(body("author/inputs.json")),P=JSON.parse(body("dependency-plan.json"));
const F=JSON.parse(A.parent_F_plan.body),O=JSON.parse(A.parent_687_plan.body);
const S=body("source/BSixEightSevenFifteenThreeFourteen.lean.txt"),full=body("audit/full.lean.txt"),imported=body("audit/imported.lean.txt"),C=JSON.parse(body("public-contracts.json"));
for(const [k,path] of Object.entries({source:"source/BSixEightSevenFifteenThreeFourteen.lean.txt",full:"audit/full.lean.txt",imported:"audit/imported.lean.txt",contracts:"public-contracts.json",plan:"dependency-plan.json"})){
 const x=A.selected[k];check("selected body literal "+k,x.body===body(path));verify(x.body,x.pin,"selected "+k);check("selected identity "+k,x.sha===x.pin.git_blob);
}
check("fixed selected source/full/imported/plan",[E.source,E.full,E.imported,E.plan].every((x,i)=>x===[A.selected.source.sha,A.selected.full.sha,A.selected.imported.sha,A.selected.plan.sha][i]));
verify(A.old_source.body,O.target.source,"complete old caller source");
check("fixed old caller source",H.pin(A.old_source.body).git_blob===E.old_source&&A.old_source.sha===E.old_source);
verify(A.future_source.body,F.targets.find(r=>r.module==="P196.Direct196Overflow.BSixteenEightFourZeroCallerThreeFourteen").source,"complete new F supplier");
check("fixed F source",H.pin(A.future_source.body).git_blob===E.future_source&&A.future_source.sha===E.future_source);
check("literal embedded parsed parent F",eq(A.parent_F_plan.data,F));
check("literal embedded parsed parent687",eq(A.parent_687_plan.data,O));
check("parent F actual body Git",H.pin(A.parent_F_plan.body).git_blob===A.parent_F_plan.sha&&A.parent_F_plan.sha==="498aa7d9219aec5e4692e7d74ba63aaa16881480");
check("parent687 actual body Git",H.pin(A.parent_687_plan.body).git_blob===A.parent_687_plan.sha&&A.parent_687_plan.sha==="5e8385f67ba3abd0909583d1de4c4a8a90f75079");
const ns="Direct196Overflow.BSixEightSevenFifteenThreeFourteen",thm="actual_six_eight_seven_fifteen_three_fourteen_history",pred="SixEightSevenFifteenThreeFourteenHistory";
const oldThm="actual_six_eight_seven_fifteen_caller_ports",oldPred="SixEightSevenFifteenCallerPortsHistory",futureThm="actual_fifteen_eleven_five_nine_three_fourteen_future";
const decl=Q.header(S,thm),args=Q.argumentsOf(decl),oldDecl=Q.header(A.old_source.body,oldThm),oldArgs=Q.argumentsOf(oldDecl),futureDecl=Q.header(A.future_source.body,futureThm),futureArgs=Q.argumentsOf(futureDecl);
const newDef=definition(S,pred),oldDef=definition(A.old_source.body,oldPred);
check("single correct namespace",eq([...S.matchAll(/^namespace (.+)$/gm)].map(m=>m[1]),[ns]));
check("correct closing namespace",S.trim().endsWith("end "+ns));
check("two literal parent imports",eq(Q.imports(S),["P196.Direct196Overflow.BSixEightSevenFifteenCallerPorts","P196.Direct196Overflow.BSixteenEightFourZeroCallerThreeFourteen"]));
check("implicit declarations disabled",S.includes("set_option autoImplicit false"));
check("asynchronous elaboration disabled",S.includes("set_option Elab.async false"));
const clean=S.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
check("no holes/custom axioms/native shortcut",!/\b(sorry|admit|axiom|opaque|unsafe|native_decide|by_contra)\b/.test(clean));
check("one theorem only",eq(Q.theoremNames(S),[thm]));
check("one predicate only",eq([...S.matchAll(/^def ([A-Za-z0-9_]+)/gm)].map(m=>m[1]),[pred]));
check("exact five explicit public arguments",eq(args.map(a=>a.name),["t","n","d","can","head"]));
check("unchanged original public binder types",eq(args,oldArgs));
check("five-argument contract",C.theorem.argument_count===5&&eq(C.theorem.argument_names,args.map(a=>a.name)));
check("whole declaration contract literal",decl===C.theorem.literal_declaration);
check("full predicate contract literal",newDef===C.complete_predicate);
check("whole previous predicate contract literal",oldDef===C.whole_previous_predicate);
check("author selected definition is exact",newDef===A.new_definition);
check("author previous definition is exact",oldDef===A.old_definition);
check("only canonical and head public proof premises",cmp(args[3].type,"Canonical (orbit 196 t) d n")&&cmp(args[4].type,"wordPrefix (columnSum d n) 4=[6,8,7,15]"));
const target=P.targets[0];
check("one theorem and one definition metadata",target.full_theorem_count===1&&target.definition_count===1);
check("complete theorem endpoint",[ns+"."+thm].join()===target.theorem_endpoints.join());
check("complete predicate endpoint",[ns+"."+pred].join()===target.definition_endpoints.join());
check("full audit import",eq(Q.imports(full),[E.module]));
check("imported audit import",eq(Q.imports(imported),[E.module]));
const ex=full.indexOf("\nexample\n")+1, exEnd=full.indexOf(" :=",ex);
if(ex<1||exEnd<0)throw Error("full theorem example boundary");
check("full theorem type is exact",cmp(full.slice(ex,exEnd),decl.replace("theorem "+thm,"example")));
const ex2=full.indexOf("\nexample (t n",exEnd),fcall=full.slice(exEnd+3,ex2).trim();
check("full audit exact endpoint and five arguments",cmp(fcall,ns+"."+thm+" t n d can head"));
const db=full.indexOf(" = (\n",ex2),de=full.indexOf("\n  ) := rfl",db);
if(db<0||de<0)throw Error("full predicate equality boundary");
check("expanded predicate audit literal",full.slice(db+6,de).trim()===rhs(newDef));
check("predicate equality uses rfl",full.trim().endsWith(") := rfl"));
check("exactly two full examples",(full.match(/^example\b/gm)||[]).length===2);
check("full audit has no replacement axioms or extra prints",!/^#print|^\s*(axiom|theorem)\b/m.test(full));
check("source reports both endpoints",eq(prints(S,ns),[ns+"."+thm,ns+"."+pred]));
check("separate imported reports both endpoints",eq(prints(imported,ns),[ns+"."+thm,ns+"."+pred]));
check("imported audit contains only import and reports",imported.split(/\r?\n/).every(l=>!l.trim()||l.startsWith("import ")||l.startsWith("#print axioms ")));

const oldOuter=conjunctions(rhs(oldDef)),newOuter=conjunctions(rhs(newDef));
check("outer conjunction retains eight guards and existential",oldOuter.length===9&&newOuter.length===9);
for(let i=0;i<8;i++)check("outer original field "+(i+1)+" unchanged",oldOuter[i]===newOuter[i],{field:oldOuter[i]});
const oldEx=existential(oldOuter[8]),newEx=existential(newOuter[8]);
check("same original r/R binders",eq(oldEx.names,["r","R"])&&eq(newEx.names,oldEx.names));
const added=conjunctions(newEx.body),oldInside=conjunctions(oldEx.body);
check("new body has old body and one appended conjunct",added.length===2);
check("whole original r/R body is literal",strip(added[0])===oldEx.body);
check("whole original body text is a single parenthesized conjunct",newEx.body.startsWith("("+oldEx.body+") ∧\n"));
const expectedAdded="_root_.Direct196Overflow.BSixteenEightFourZeroCallerThreeFourteen.FifteenElevenFiveNineThreeFourteenFutureAt (t-1) R r";
check("new conclusion uses same predecessor clock/width/digits",cmp(added[1],expectedAdded));
check("old body retains prior physical history and older F conclusion",oldInside.length===2);
check("older F conclusion remains literal",cmp(oldInside[1],"_root_.Direct196Overflow.BSixteenEightFourZeroCallerPorts.FifteenElevenFiveNineSelectedFutureAt (t-1) R r"));
const prior=conjunctions(oldInside[0]);
check("prior physical history has nine fields before a/b",prior.length===10);
const priorFields=[
"Canonical (orbit 196 (t-1)) r R",
"Admissible R (columnSum r R)",
"5≤R",
"R+1=n",
"nextWidth (columnSum r R) R=n",
"(∀ i, i<n → nextColumns (columnSum r R) R i=columnSum d n i)",
"carry (columnSum r R) R=1",
"columnSum r R 0=15",
"OverflowTail [8,7,columnSum d n 3] (segment (columnSum r R) 1 3) 15 1 1"];
for(let i=0;i<priorFields.length;i++)check("original predecessor field "+(i+1),cmp(prior[i],priorFields[i]));
const ab=existential(prior[9]),abFields=conjunctions(ab.body);
check("original a/b witnesses retained",eq(ab.names,["a","b"]));
const expectedAB=[
"a<2","b<2","(a=1 ∨ b=1)",
"wordPrefix (columnSum r R) 3=[15,2+9*a,5+9*b]",
"carry (columnSum r R) 1=1","carry (columnSum r R) 2=a","carry (columnSum r R) 3=b",
"a=1","b=0","9≤R","3≤t-1","wordPrefix (columnSum r R) 4=[15,11,5,9]",
"carry (columnSum r R) (R-1)=1","carry (columnSum r R) (R-2)=0","carry (columnSum r R) (R-3)=1",
"carry (columnSum r R) 4=0","carry (columnSum r R) (R-4)=1",
"actualState R (columnSum r R) 1=⟨1,1,1,6,true⟩",
"actualState R (columnSum r R) 2=⟨1,1,0,1,true⟩",
"actualState R (columnSum r R) 3=⟨1,0,1,6,true⟩",
"actualState R (columnSum r R) 4=⟨1,0,1,0,true⟩",
"((R=9 ∨ R=10) → 10≤columnSum r R 4)",
"(R=9 → columnSum r R 4%2=0)"];
check("all23 a/b-body fields retained",abFields.length===23);
for(let i=0;i<expectedAB.length;i++)check("same predecessor bit/port/corner field "+(i+1),cmp(abFields[i],expectedAB[i]));
const proof=S.slice(S.indexOf(" := by",S.indexOf("theorem "+thm))+6,S.indexOf("\n#print axioms",S.indexOf("theorem "+thm))).trim();
check("original body copied before projections",proof.includes("have keepBody := body")&&proof.includes("have prior := body.1")&&proof.indexOf("have keepBody := body")<proof.indexOf("have prior := body.1"));
const obtains=[...proof.matchAll(/obtain ⟨([\s\S]*?)⟩ := (old|prior)\b/g)];
check("exactly two single unpack operations",obtains.length===2);
const outerNames=["can0","head3","room","clock","bound","head4","wide","oldClock","r","R","body"];
const priorNames=["canR","_ad","_roomR","_width","_next","_maps","_one","_headR","_tail","a","b","_abit","_bbit","_live","_sourcePrefix","_low1","_low2","_low3","_aone","_bzero","_wideR","_clockR","sourceHead","_far1","_far2","_far3","_low4","far4","_remaining"];
check("old full existential unpack field order",obtains[0]&&eq(obtains[0][1].split(",").map(x=>x.trim()),outerNames)&&obtains[0][2]==="old");
check("prior physical witness unpack field order",obtains[1]&&eq(obtains[1][1].split(",").map(x=>x.trim()),priorNames)&&obtains[1][2]==="prior");
check("remaining states and short-width corners not unpacked or lost",abFields.slice(17).length===6&&priorNames.at(-1)==="_remaining");
const oldName="_root_.Direct196Overflow.BSixEightSevenFifteenCallerPorts."+oldThm;
const newName="_root_.Direct196Overflow.BSixteenEightFourZeroCallerThreeFourteen."+futureThm;
const oldCall=call(proof,oldName,"\n  obtain "),newCall=call(proof,newName,"\n  exact ");
check("old supplier five arguments literal",eq(oldCall,["t","n","d","can","head"]));
check("new F supplier six arguments literal",eq(newCall,["(t-1)","R","r","canR","sourceHead","far4"]));
check("old supplier binder count five",oldArgs.length===5);
check("F supplier binder count six",futureArgs.length===6);
const oldEvidence={t:"Nat",n:"Nat",d:"Nat → Nat",can:args[3].type,head:args[4].type};
for(let i=0;i<5;i++){
 const b={supplier:oldName,index:i+1,formal:oldArgs[i].name,actual:oldCall[i],expected_type:oldArgs[i].type,provided_type:oldEvidence[oldCall[i]]};
 bindings.push(b);check("old supplier ordered argument "+(i+1),cmp(b.expected_type,b.provided_type),b);
}
const subst={t:"(t-1)",n:"R",d:"r"};
const evidence={"(t-1)":"Nat",R:"Nat",r:"Nat → Nat",canR:prior[0],sourceHead:abFields[11],far4:abFields[16]};
for(let i=0;i<6;i++){
 const b={supplier:newName,index:i+1,formal:futureArgs[i].name,actual:newCall[i],expected_type:substitute(futureArgs[i].type,subst),provided_type:evidence[newCall[i]]};
 bindings.push(b);check("new F ordered argument "+(i+1),cmp(b.expected_type,b.provided_type),b);
}
check("new F canonical argument is the actual predecessor field",cmp(prior[0],"Canonical (orbit 196 (t-1)) r R"));
check("new F head argument is the selected actual151159 field",cmp(abFields[11],"wordPrefix (columnSum r R) 4=[15,11,5,9]"));
check("new F selected premise is precisely physical far4",cmp(abFields[16],"carry (columnSum r R) (R-4)=1"));
check("new F has no extra D109 premise",eq(futureArgs.map(a=>a.name),["t","n","d","can","head","selected"]));
check("reconstructs original body plus appended result on same witnesses",cmp(proof.slice(proof.lastIndexOf("\n  exact ")).trim(),"exact ⟨can0,head3,room,clock,bound,head4,wide,oldClock,r,R,keepBody,attached⟩"));
check("no second row selection/clock repair in new proof",!/\b(canonical_unique|omega|simp|rw|choose|rcases|by_cases|cases|induction)\b/.test(proof));
check("no global impossibility claim",!/\bFalse\b/.test(decl)&&!/\bFalse\b/.test(rhs(newDef)));
check("all original8 guards reconstructed once",outerNames.slice(0,8).every(n=>proof.includes(n)));

const inherited=P.providers,pending=P.pending_providers,targetMap=Object.fromEntries(P.targets.map(r=>[r.module,r]));
const rows={...inherited,...pending,...targetMap},modules=Object.keys(rows);
check("inherited170 pending90 target1",Object.keys(inherited).length===170&&Object.keys(pending).length===90&&P.targets.length===1);
check("inherited object metadata148 historical null22",Object.values(inherited).filter(r=>r.object!=null).length===148&&Object.values(inherited).filter(r=>r.object==null).length===22);
check("declaration counts exact",P.inherited_provider_count===170&&P.pending_provider_count===90&&P.target_count===1&&P.node_count===261&&P.project_import_edges===401);
check("all row classes disjoint",new Set([...Object.keys(inherited),...Object.keys(pending),...Object.keys(targetMap)]).size===261);
check("fixed parent plans literal",eq(P.parent_plans,[A.parent_F_plan.sha,A.parent_687_plan.sha]));
check("literal parent F161 inherited count",Object.keys(F.providers).length===161);
for(const [m,r] of Object.entries(F.providers))check("F inherited whole-row literal "+m,eq(inherited[m],r));
const extras=Object.keys(inherited).filter(m=>!(m in F.providers));
const expectedExtras=[
"P196.Actual196ThreeTwoObstruction",
"P196.Actual196TwoFourteenOuterOneZeroFiveFamilyThreeFourThreeBalances",
"P196.Actual196TwoFourteenOuterOneZeroFiveFamilyThreeFourThreeObstruction",
"P196.Direct196Overflow.BSixEightSevenFourthBound",
"P196.Direct196Overflow.BFifteenTwoFiveObstruction",
"P196.Direct196Overflow.BSixEightSevenGrowingRefinement",
"P196.Direct196Overflow.BOneFiveNineFifteenReturn",
"P196.Direct196Overflow.BSixEightSevenSelectedGrowing",
"P196.Direct196Overflow.BSixEightSevenFifteenHistory"];
check("exact nine original687 additions",eq(extras,expectedExtras));
for(const m of extras)check("687 additional whole-row literal "+m,eq(inherited[m],O.accepted_providers[m]));
const shared=Object.keys(O.accepted_providers).filter(m=>m in F.providers);
check("exact137 shared inherited records",shared.length===137);
for(const m of shared)check("shared parent inherited row consistent "+m,eq(O.accepted_providers[m],F.providers[m]));
check("literal F87 pending count",Object.keys(F.pending_providers).length===87);
for(const [m,r] of Object.entries(F.pending_providers))check("F pending whole-row literal "+m,eq(pending[m],r));
for(const r of F.targets)check("former F target remains pending literal "+r.module,eq(pending[r.module],r));
check("old687 target promoted only to pending literal",eq(pending[O.target.module],O.target));
check("exact new pending set",eq(Object.keys(pending).filter(m=>!(m in F.pending_providers)),[...F.targets.map(r=>r.module),O.target.module]));
const variants=[];
for(const [m,r] of Object.entries(O.pending_providers)){
 if(eq(pending[m],r))check("old687 shared pending row literal "+m,true);
 else {
  const v=P.metadata_variants.find(v=>v.module===m);variants.push(m);
  check("differing old pending metadata explicitly retained "+m,!!v&&eq(v.alternate_literal_row,r));
  check("metadata variant source triple unchanged "+m,eq(pinOf(pending[m].source),pinOf(r.source)));
  check("metadata variant imports unchanged "+m,eq(pending[m].imports,r.imports));
  check("metadata variant retains selected F whole row "+m,eq(pending[m],F.pending_providers[m]));
 }
}
check("one exact recorded caller-port metadata variant",eq(variants,["P196.Direct196Overflow.BSixteenEightFourZeroCallerPorts"])&&P.metadata_variants.length===1);
for(const [m,r] of Object.entries(pending))check("pending object not invented "+m,r.object==null&&!/^ACCEPTED|^PASS_ALL|^NATIVE_PASS/.test(String(r.status)));
for(const m of expectedExtras.slice(0,3)){
 check("original CP162 three-stage qualification literal "+m,inherited[m].authority.kind==="LITERAL_ORIGINAL_PASSED_THREE_STAGE_RESULT");
 check("no fourth/full-type imputation "+m,inherited[m].authority.current_full_type_audit_imputed===false);
}
check("target source-only status",target.status==="SOURCE_ONLY_UNCOMPILED"&&P.status==="SOURCE_ONLY_UNCOMPILED");
check("target source pin literal",eq(pinOf(target.source),H.pin(S)));
check("target full audit pin literal",eq(pinOf(target.audit),H.pin(full)));
check("target imported audit pin literal",eq(pinOf(target.imported_audit),H.pin(imported)));
check("target imports match complete source",eq(target.imports,Q.imports(S)));
check("old caller imports match complete source",eq(pending[O.target.module].imports,Q.imports(A.old_source.body)));
const fmodule="P196.Direct196Overflow.BSixteenEightFourZeroCallerThreeFourteen";
check("new F imports match complete source",eq(pending[fmodule].imports,Q.imports(A.future_source.body)));
check("graph has every row exactly once",eq(Object.keys(P.graph).sort(),modules.slice().sort()));
check("standard roots exact",eq(P.standard_roots,["Lean","Std"]));
const topo=P.topological_order,pos=Object.fromEntries(topo.map((m,i)=>[m,i]));
check("topological order is a261-node permutation",topo.length===261&&new Set(topo).size===261&&eq(topo.slice().sort(),modules.slice().sort()));
let edgeCount=0,standardCount=0;
for(const [m,r] of Object.entries(rows)){
 check("row module key "+m,r.module===m);
 check("graph retains full literal imports "+m,eq(P.graph[m],r.imports));
 check("no duplicate imports "+m,new Set(P.graph[m]).size===P.graph[m].length);
 for(const d of P.graph[m]){
  if(d.startsWith("P196.")){
   edgeCount++;check("project import resolved and ordered "+m+" -> "+d,!!rows[d]&&pos[d]<pos[m]);
  }else{standardCount++;check("only declared standard root "+m+" -> "+d,P.standard_roots.includes(d));}
 }
}
check("exact401 project edges and71 standard imports",edgeCount===401&&standardCount===71);
const seen=new Set(),active=new Set();let cycle=false;
function visit(m){if(active.has(m)){cycle=true;return;}if(seen.has(m))return;active.add(m);for(const d of P.graph[m]||[])if(d.startsWith("P196."))visit(d);active.delete(m);seen.add(m);}
visit(E.module);
check("acyclic actual target reachability",!cycle);
check("target reaches all261 and no extra nodes",seen.size===261&&eq([...seen].sort(),modules.slice().sort()));
const mc=P.minimal_target_closures[E.module];
check("minimal closure matches actual reachability",mc.node_count===261&&eq(mc.modules.slice().sort(),[...seen].sort())&&Object.keys(P.minimal_target_closures).length===1);
const originalBody=body("history/original-plan.json"),original=JSON.parse(originalBody),correction=JSON.parse(body("history/plan-correction.json"));
check("original missing only target graph row",!(E.module in original.graph)&&Object.keys(original.graph).length===260);
const restored=JSON.parse(JSON.stringify(original));restored.graph[E.module]=target.imports;
check("selected parsed plan exactly restores one root graph row",eq(restored,P));
const addition=",\n    "+JSON.stringify(E.module)+": [\n"+target.imports.map(m=>"      "+JSON.stringify(m)).join(",\n")+"\n    ]";
check("exact graph addition occurs once",body("dependency-plan.json").split(addition).length===2);
check("literal plan inverse returns original bytes",body("dependency-plan.json").replace(addition,"")===originalBody);
check("plan correction is211 UTF8 bytes",H.utf8(body("dependency-plan.json")).length-H.utf8(originalBody).length===211);
check("plan correction pins exact history",correction.original==="2d0018e778632b5cf517e6778805d1204e6f4288"&&correction.selected===E.plan);
check("original target/source/audits already present",eq(original.targets,P.targets));
check("recorded error is metadata TypeError not Lean failure",correction.observed_error==="TypeError: plan.graph[m] is not iterable"&&correction.native===0&&correction.source_changes===0);
check("candidate retains no native/provider/object actions",P.native_actions===0&&P.accepted_provider_replays===0&&P.object_acquisitions===0);
verify(I.inherited_F_peer.packet.body,I.inherited_F_peer.packet.pin,"completed distinct F peer packet");
verify(I.inherited_F_peer.report.body,I.inherited_F_peer.report.pin,"completed distinct F peer report");
const fpr=JSON.parse(I.inherited_F_peer.report.body),fpm=JSON.parse(I.inherited_F_peer.packet.body);
check("fixed completed F peer identities",I.inherited_F_peer.packet.pin.git_blob==="5d866fbb71daed0102a6ce92afce7a536bf3b824"&&I.inherited_F_peer.report.pin.git_blob==="62405b3acd16a2dd8f73f25c898fedc689d7f451");
check("F prior review remains source-only native-pending",fpr.status==="PASS_DISTINCT_SOURCE_API_NATIVE_PENDING"&&fpr.native_actions===0&&fpr.provider_proof_replays===0);
check("F selected source bound by prior distinct review",fpr.targets.some(r=>r.module===fmodule&&r.source.git_blob===E.future_source));
check("prior F2892 checks are referenced not rerun",fpr.executed.checks.total===2892&&fpr.executed.checks.failed===0);
check("current reviewer authorship qualification explicit",I.qualification.includes("authored upstream Wzero")&&I.qualification.includes("no independent re-review"));
const failed=checks.filter(c=>c.status==="FAIL");
return {
 schema:"p196-original687-three-fourteen-distinct-peer-result-v1",
 status:failed.length?"FAIL_SOURCE_OR_METADATA_REVIEW":"PASS_DISTINCT_SOURCE_API_NATIVE_PENDING",
 counts:{total:checks.length,passed:checks.length-failed.length,failed:failed.length},
 ordered_argument_bindings:bindings.length,supplier_calls:2,
 graph:{inherited:170,with_object_metadata:148,historical_null_object:22,pending:90,targets:1,nodes:modules.length,project_edges:edgeCount,standard_import_edges:standardCount,minimal_target_nodes:seen.size},
 predicate:{original_outer_fields:8,predecessor_fields_before_ab:9,ab_fields:23,retained_remaining_fields:6,appended_conjuncts:1},
 plan_delta:{added_root_rows:1,bytes:211,original:correction.original,selected:correction.selected},
 subjects:{source:H.pin(S),full_audit:H.pin(full),imported_audit:H.pin(imported),plan:H.pin(body("dependency-plan.json"))},
 checks,bindings,failed_checks:failed,
 native_actions:0,provider_proof_replays:0,object_acquisitions:0,ref_actions:0,
 qualification:"Executed JavaScript checks establish source text, API argument, literal predicate and graph identities. They do not execute Lean, validate compiled axioms, or change historical three/four-gate authority. The reviewer authored upstream bridges; this distinct peer covers only Root's new consumer."
};
};
