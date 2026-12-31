function inspectClusterSource(H,S,P,I) {
 const checks=[], norm=s=>P.mask(s).replace(/\s+/g," ").replace(/\s*([(){}\[\]])\s*/g,"$1").trim();
 const eq=(name,a,b)=>checks.push({name,pass:JSON.stringify(a)===JSON.stringify(b),actual:a,expected:b});
 const yes=(name,x)=>checks.push({name,pass:!!x});
 const ds=S.scan(I.CLUSTER),D=Object.fromEntries(ds.map(d=>[d.name,d]));
 const own=ds.filter(d=>!d.private);
 eq("selected source identity",H.ident(I.CLUSTER),{bytes:21786,sha256:"2006bc394f3ae65cf52a14c61c867a55bfd0802edc0f74a5f0305ec12c80a186",git_blob:"fa7e30ef7d5e63eaac04edcb6a86cb0435a3ffbc"});
 eq("direct imports",I.CLUSTER.match(/^import .+$/gm),[
 "import P196.Direct196Nongrowth.TwoEntryBothReversedOneFourExit",
 "import P196.Direct196Nongrowth.TwoEntryH11RejoinTransport",
 "import P196.Direct196Nongrowth.TwoEntryReversedHSixExit",
 "import P196.Direct196Nongrowth.TwoEntryBothReversedFourRejoin"]);
 eq("only selected options",I.CLUSTER.match(/^set_option .+$/gm),["set_option autoImplicit false","set_option Elab.async false"]);
 eq("public inventory",own.map(d=>[d.name,d.kind,d.arity]),[
 ["UniformEndpointAt","def",7],["ClusterStateAt","def",9],["ClusterLowAt","def",9],
 ["ClusterDirectFlatAt","def",9],["ClusterTerminalAt","def",10],["ClusterEdgeAt","def",11],
 ["ClusterTrace","def",12],["ClusterResolutionData","def",10],
 ["cluster_macro_step","theorem",22],["cluster_to_classified_terminal","theorem",22]]);
 eq("private inventory",ds.filter(d=>d.private).map(d=>[d.name,d.kind,d.arity]),[["select_uniform_endpoint","theorem",7]]);
 eq("raw source query inventory",[...I.CLUSTER.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]),[]);
 yes("no admitted or native proof",!/\b(?:axiom|sorry|admit|native_decide|unsafe|run_tac|elab)\b/.test(P.mask(I.CLUSTER)));
 yes("no unavailable tactic or minimum",!/\bby_contra\b|\bNat\.find\b/.test(P.mask(I.CLUSTER)));
 yes("no new actual orbit or predecessor selector",!/\bCanonical\b|\borbit\b|previous_columns|canonical_step_digits|FirstGReturn|PostReturn|growing_first_low_exit_by_center/.test(P.mask(I.CLUSTER)));
 yes("no old phase reentry assertion",!/\bTenCarryPhaseAt\b/.test(P.mask(I.CLUSTER)));
 const args=["W","P","q","h","p","g","u","v","i","j","ctx","hu","hv","cu","cv","uv","vq","limit","room","state","exited","before"];
 for(const n of ["cluster_macro_step","cluster_to_classified_terminal"])eq("original ordered 22 "+n,D[n].args,args);
 eq("two public caller binders literal",D.cluster_macro_step.binders,D.cluster_to_classified_terminal.binders);
 const edge=D.ClusterEdgeAt.body,trace=D.ClusterTrace.body,result=D.ClusterResolutionData.body;
 yes("strict edge bound stored first",/^i < t ∧ t ≤ j ∧/.test(edge));
 const originals=[
 "ClusterStateAt W P q h p g u v i","SameGrowingCoupledContext W P q h p g",
 "Admissible W u","Admissible W v","carry u W = 0","carry v W = 0",
 "(∀ s, s < W → nextColumns u W s = v s)","(∀ s, s < W → nextColumns v W s = q s)",
 "i ≤ j","j < W","GrowingCoupledLowExit W P q h p g j",
 "(∀ s, i ≤ s → s < j → GrowingCoupledNineAt W P q h p g s)"
 ];
 yes("complete original frame precedes trace",norm(result).startsWith(norm(originals.join(" ∧ ")+" ∧")));
 yes("positive finite certificate bound",norm(result).includes(norm("∃ count path, 0 < count ∧ count ≤ j - i ∧")));
 yes("whole typed path retained",norm(trace)===norm("path 0 = i ∧ ∀ n, n < count → ClusterStateAt W P q h p g u v (path n) ∧ ClusterEdgeAt W P q h p g u v (path n) (path (n + 1)) j"));
 yes("classified low terminal",norm(D.ClusterTerminalAt.body).includes(norm("t = j ∧ GrowingCoupledLowExit W P q h p g t ∧ ClusterLowAt W P q h p g u v t")));
 eq("complete direct-flat state",norm(D.ClusterDirectFlatAt.body),norm("H4NineAt W P q h p g u v t 8 9 9 0 1 0 1 ∧ FlatNineAt P h p g t"));
 yes("direct-flat strict endpoint",norm(D.ClusterTerminalAt.body).includes(norm("t < j ∧ ClusterDirectFlatAt W P q h p g u v t")));
 const callOwners={
 reversed_h_to_existing_exit:"RH",h_four_departure_transport:"H4",h_six_departure_to_same_exit:"H_SIX",
 reversed_p_to_existing_exit:"RP",reversed_p_departure_step:"HIGH_STEP",h11_rejoin_to_existing_exit:"H11",
 reversed_p_high_nine_step:"HIGH_NINE",both_reversed_to_existing_exit:"BOTH",
 one_four_to_existing_exit:"ONE_FOUR",h4_rejoin_to_existing_exit:"H4_NEW"};
 const macro=D.cluster_macro_step.body;
 for(const[n,k]of Object.entries(callOwners)){
  const d=S.scan(I[k]).find(d=>d.name===n);
  yes("exact macro owner exists "+n,!!d);
  eq("single existing macro call "+n,[...macro.matchAll(new RegExp("\\b"+n+"\\b","g"))].length,1);
  if(d)eq("macro ordered input words "+n,d.args.slice(0,10),["W","P","q","h","p","g","u","v",k==="H4"||k==="H_SIX"?"s":"i","j"]);
 }
 eq("selected old transport witnesses",macro.split("select_uniform_endpoint").length-1,5);
 eq("already-returned rejoin witnesses",macro.split("transported.2.2").length-1,2);
 yes("H11 returned data retained",edge.includes("H11RejoinData W P q h p g u v i j"));
 yes("new H4 returned data retained",edge.includes("BothReversedFourRejoinData W P q h p g u v i j"));
 yes("H11 selected RH count retained",norm(edge).includes(norm("ReversedHExitData W P q h p g u v (i + 2) j ∧ UniformEndpointAt")));
 yes("new H4 selected RP count retained",norm(edge).includes(norm("ReversedPExitData W P q h p g u v (i + 2) j ∧ UniformEndpointAt")));
 for(const n of ["ReversedHExitData","H4TransportData","H6FollowingAt","ReversedPExitData","ReversedPHighStepData","H11RejoinData","BothReversedExitData","OneFourExitData","BothReversedFourRejoinData"])yes("complete edge record "+n,edge.includes(n));
 const select=D.select_uniform_endpoint.body;
 yes("original count destructured once",select.includes("rcases old with ⟨count, positive, bound, savedWalk, lastStep, outcome⟩"));
 yes("same count and full fields returned",select.includes("⟨count, positive, bound, savedWalk, lastStep, outcome, rfl⟩"));
 yes("uniform endpoint full last step",D.UniformEndpointAt.body.includes("step (i + count - 1) j"));
 yes("uniform endpoint same count equality",D.UniformEndpointAt.body.includes("t = i + count"));
 const proof=D.cluster_to_classified_terminal.body;
 yes("bounded Nat induction",proof.includes("intro fuel\n    induction fuel with"));
 yes("same global j in local invariant",proof.includes("have seek : ∀ fuel start, start ≤ j → j - start ≤ fuel"));
 yes("strict progress before recursion",proof.indexOf("have advance := edge.1")<proof.indexOf("ih t (by omega) (by omega)"));
 yes("recursive before is restricted original",proof.includes("exact beforeStart x (by omega) hi"));
 yes("same exit in macro calls",proof.split("startLimit room current exited beforeStart").length-1===2);
 yes("terminal nonempty path",proof.includes("refine ⟨1, path, by decide, by omega, ?_, ?_⟩"));
 yes("continued path prepended",proof.includes("let extended : Nat → Nat\n          | 0 => start\n          | n + 1 => path n"));
 yes("first endpoint uses existing path origin",proof.includes("rw [walk.1]\n            exact ⟨current, edge⟩"));
 yes("all later typed edges reused",proof.includes("exact walk.2 n (by omega)"));
 yes("same recursive terminal",proof.includes("change ClusterTerminalAt W P q h p g u v (path count) j\n          exact terminal"));
 yes("whole input frame returned first",proof.includes("refine ⟨state, ctx, hu, hv, cu, cv, uv, vq, limit, room, exited, before, ?_⟩"));
 yes("initial exact distance budget",proof.includes("exact seek (j - i) i limit (Nat.le_refl (j - i)) state before"));
 const failed=checks.filter(c=>!c.pass);
 return {schema:"p196.independent.cluster.source-inspection.v1",status:failed.length?"FINDINGS":"PASS_SOURCE_INSPECTION_ONLY_UNCOMPILED",checks,total:checks.length,passed:checks.length-failed.length,failed,execution:{native:0,host:0,provider:0,ref:0,enumeration:0}};
}

function reviewCluster(H,S,P,I,CText,RText,extra,authorObserved) {
 const sourceI={CLUSTER:I.SOURCE,RH:I.OWNER_RH,H4:I.OWNER_H4,H_SIX:I.OWNER_H6,RP:I.OWNER_RP,HIGH_STEP:I.OWNER_H14,H11:I.OWNER_H11,HIGH_NINE:I.OWNER_HIGH,BOTH:I.OWNER_BR,ONE_FOUR:I.OWNER_H1,H4_NEW:I.OWNER_NEW_H4};
 const checks=inspectClusterSource(H,S,P,sourceI).checks;
 const norm=s=>P.mask(s).replace(/\s+/g," ").replace(/\s*([(){}\[\]])\s*/g,"$1").trim();
 const short=v=>{const t=typeof v==="string"?v:JSON.stringify(v);return t&&t.length>220?{form:typeof v==="string"?"TEXT":"JSON",identity:H.ident(t)}:v;};
 const eq=(name,a,b)=>checks.push({name,pass:JSON.stringify(a)===JSON.stringify(b),actual:short(a),expected:short(b)});
 const yes=(name,v)=>checks.push({name,pass:!!v});
 const C=JSON.parse(CText),R=JSON.parse(RText),A=JSON.parse(I.API),V=JSON.parse(I.INVERSE),U=JSON.parse(I.SUPPLY);
 const M=Object.fromEntries(C.members.map(m=>[m.path,m])),IM=JSON.parse(M["CHECK_INPUTS.json"].body);
 eq("author complete identity",H.ident(CText),{bytes:2369812,sha256:"eaa0777f6ce539aa7cacd817163537b68970ef69447fc9e15f05c1fa0125e678",git_blob:"f353f73f9f68100b750ade742ec36ab015bfbc5a"});
 eq("author receipt identity",H.ident(RText).git_blob,"8219fc38185db08bb26fd111f6acdd4668637651");
 eq("receipt joins complete",R.complete,H.ident(CText));
 eq("fourteen author members",C.members.length,14);
 for(const m of C.members){
  eq("whole carrier member "+m.path,H.ident(m.body),m.identity);
  eq("receipt member "+m.path,R.members.find(r=>r.path===m.path)?.identity,m.identity);
 }
 eq("selected API source",A.source,H.ident(I.SOURCE));
 eq("selected API public",A.public_audit,H.ident(I.PUBLIC));
 eq("selected API full",A.full_audit,H.ident(I.FULL));
 eq("receipt selection exact",R.selected,C.selected);
 for(const[k,ref]of Object.entries(IM.inputs))eq("exact author input "+k,H.ident(I[k]),ref.identity);
 eq("frozen input count",Object.keys(IM.inputs).length,28);
 const rolePaths={SOURCE:"sources/P196/Direct196Nongrowth/TwoEntryReversedClusterCertificate.lean",PUBLIC:"audits/ClusterPublicFull.lean",FULL:"audits/ClusterAllFull.lean",API:"FULL_API.json",INVERSE:"EXACT_INVERSE.json",SUPPLY:"SAME_SUPPLY.json"};
 for(const[k,path]of Object.entries(rolePaths))eq("same embedded selected body "+k,M[path].body,I[k]);
 const ds=S.scan(I.SOURCE),D=Object.fromEntries(ds.map(d=>[d.name,d])),pub=ds.filter(d=>!d.private);
 for(const d of ds){
  const a=A.declarations.find(x=>x.name===d.name);
  yes("own API declaration "+d.name,!!a);if(!a)continue;
  for(const k of ["name","qualified","namespace","kind","header","binders","type","args","arity","body","declaration","private","offset"])eq("own literal "+d.name+"/"+k,d[k],a[k]);
  eq("own API source owner "+d.name,a.owner,H.ident(I.SOURCE));
  eq("own declaration identity "+d.name,H.ident(d.declaration),a.identity);
 }
 const pb=P.blocks(I.PUBLIC),fb=P.blocks(I.FULL);
 const inv=bs=>({queries:bs.length,arguments:bs.reduce((n,b)=>n+b.args.length,0),bodies:bs.filter(b=>/\brfl\b/.test(b.proof)||(/constructor/.test(b.proof)&&/h\.width, h\.columns, h\.carry_bounds, h\.digits/.test(b.proof))).length});
 eq("public complete counts",inv(pb),{queries:10,arguments:121,bodies:8});
 eq("full complete counts",inv(fb),{queries:386,arguments:3675,bodies:219});
 eq("full query uniqueness",new Set(fb.map(b=>b.query)).size,386);
 eq("full API assertion count",A.assertions.length,386);
 const fullBy=new Map(fb.map(b=>[b.query,b]));
 for(let z=0;z<fb.length;z++){
  const b=fb[z],a=A.assertions[z];
  eq("full exact query "+z,b.query,a.query);
  eq("full exact binders "+z,b.binders,a.binders);
  eq("full exact argument order "+z,b.args,a.args);
  eq("full exact type "+z,b.type,a.type);
  eq("full exact proof "+z,norm("by "+b.proof),norm(a.proof));
  eq("full exact assertion "+z,b.block,a.block);
  eq("full assertion identity "+z,H.ident(b.block),a.identity);
 }
 for(let z=0;z<pub.length;z++){
  const d=pub[z],b=pb[z],f=fullBy.get(d.qualified);
  eq("new public query "+d.name,b.query,d.qualified);
  eq("new binder scope "+d.name,norm(b.binders),norm(d.binders));
  eq("new ordered actual args "+d.name,b.args,d.args);
  eq("new complete type or body "+d.name,norm(b.type),norm(d.kind==="def"?d.qualified+" "+d.args.join(" ")+" ↔ ("+d.body+")":d.type));
  eq("new complete proof application "+d.name,norm(b.proof),norm(d.kind==="def"?"exact Iff.rfl":"exact "+d.qualified+" "+d.args.join(" ")));
  eq("new full assertion unchanged "+d.name,f?.block,b.block);
  yes("new public own namespace visible "+d.name,b.opens.includes(d.namespace));
  yes("new full own namespace visible "+d.name,f?.opens.includes(d.namespace));
 }
 const chunks=[I.PARENT_FULL,I.H11_PUBLIC,I.H6_PUBLIC,I.NEW_H4_PUBLIC,I.PUBLIC];
 const imports=[...new Set(chunks.flatMap(s=>[...s.matchAll(/^import (.+)$/gm)].map(m=>m[1])))];
 const rebuilt=imports.map(m=>"import "+m).join("\n")+"\n\n"+chunks.map(s=>s.replace(/^import .+\n/gm,"").replace(/^\n+/,"")).join("\n");
 eq("complete inherited audit assembly",rebuilt,I.FULL);
 let offset=0;
 for(let c=0;c<chunks.length;c++){
  const old=P.blocks(chunks[c]);
  for(let n=0;n<old.length;n++){
   eq("inherited full assertion "+c+"/"+n,fb[offset+n].block,old[n].block);
   eq("inherited exact query "+c+"/"+n,fb[offset+n].query,old[n].query);
  }
  offset+=old.length;
 }
 eq("all full assertions covered by chunks",offset,386);
 const cache={};
 for(const a of A.owner_contracts){
  const key="OWNER_"+a.source_role;if(!cache[key])cache[key]=S.scan(I[key]);
  const d=cache[key].find(d=>d.name===a.name);
  yes("imported defining declaration "+a.qualified,!!d);if(!d)continue;
  eq("imported exact owner "+a.qualified,H.ident(I[key]),a.owner);
  for(const k of ["header","binders","type","body","declaration"])eq("imported source/API "+a.qualified+"/"+k,norm(d[k]),norm(a[k]));
  eq("imported args "+a.qualified,d.args,a.args);eq("imported arity "+a.qualified,d.arity,a.arity);
  eq("imported declared identity "+a.qualified,H.ident(a.declaration),a.identity);
  yes("imported exact declaration substring "+a.qualified,I[key].includes(a.declaration));
  const b=fullBy.get(a.qualified);yes("imported full audit exists "+a.qualified,!!b);if(!b)continue;
  eq("imported full binder "+a.qualified,norm(b.binders),norm(d.binders));
  eq("imported full ordered arguments "+a.qualified,b.args,d.args);
  eq("imported full body/type "+a.qualified,norm(b.type),norm(d.kind==="def"?d.qualified+" "+d.args.join(" ")+" ↔ ("+d.body+")":d.type));
  eq("imported full application "+a.qualified,norm(b.proof).replace(/^exact @/,"exact "),norm(d.kind==="def"?"exact Iff.rfl":"exact "+d.qualified+" "+d.args.join(" ")));
  yes("imported own namespace visible "+a.qualified,b.opens.includes(d.namespace));
 }
 eq("all imported public contracts",A.owner_contracts.length,66);
 for(const a of [...A.primitive_used,...A.base_contracts]){
  const src=I[a.input];eq("primitive/base owner "+a.qualified,H.ident(src),a.source_identity);
  yes("primitive/base complete declaration "+a.qualified,src.includes(a.declaration));
  eq("primitive/base declaration identity "+a.qualified,H.ident(a.declaration),a.identity);
  yes("primitive/base audit "+a.qualified,fullBy.has(a.qualified));
  if(a.body!==null){
   const b=fullBy.get(a.qualified);eq("primitive/base binder "+a.qualified,norm(b.binders),norm(a.binders));
   const sep=a.type==="Prop"?" ↔ ":" = ";
   eq("primitive/base body "+a.qualified,norm(b.type),norm(a.qualified+" "+a.args.join(" ")+sep+"("+a.body+")"));
  }
 }
 const carry=A.primitive_used.find(d=>d.name==="carry");
 eq("exact carry owner",carry.qualified,"DecimalDigits.carry");
 yes("no erroneous FoldedDecimal.carry reference",!/\bFoldedDecimal\.carry\b/.test(P.mask(I.FULL)));
 const carryAudit=fullBy.get("DecimalDigits.carry");
 eq("full recursive carry body",norm(carryAudit.type),norm("DecimalDigits.carry q = (fun n => match n with | 0 => 0 | i + 1 => (q i + DecimalDigits.carry q i) / 10)"));
 const flat=S.scan(I.DIRECT_TRANSPORT).find(d=>d.name==="FlatNineAt"),af=A.flat_owner;
 eq("flat exact owner",af.owner,H.ident(I.DIRECT_TRANSPORT));
 for(const k of ["header","binders","type","body","declaration"])eq("flat source/API "+k,norm(flat[k]),norm(af[k]));
 eq("flat full body",norm(fullBy.get(flat.qualified).type),norm(flat.qualified+" "+flat.args.join(" ")+" ↔ ("+flat.body+")"));
 const nsToRole=Object.fromEntries(Object.entries(sourceI).map(([k,s])=>["P196."+S.scan(s)[0].namespace,k]));
 const reached=new Set(),edges=[];
 function visit(k){if(reached.has(k))return;reached.add(k);for(const m of sourceI[k].matchAll(/^import (\S+)$/gm)){const next=nsToRole[m[1]];edges.push({from:k,module:m[1],to:next??null});if(next)visit(next);}}
 visit("CLUSTER");
 for(const role of ["RH","H4","H_SIX","RP","HIGH_STEP","H11","HIGH_NINE","BOTH","ONE_FOUR","H4_NEW"])yes("actual import path reaches "+role,reached.has(role));
 eq("bounded import boundary",edges.filter(e=>e.to===null).map(e=>e.module),["P196.Direct196Nongrowth.TwoEntryTenSixDepartureTransition"]);
 const [prefix,tail]=V.full_audit.changes;
 eq("additive source before",V.source_addition.before,null);
 eq("additive source body",V.source_addition.body,I.SOURCE);
 eq("additive source after",V.source_addition.after,H.ident(I.SOURCE));
 eq("additive public before",V.public_audit_addition.before,null);
 eq("additive public body",V.public_audit_addition.body,I.PUBLIC);
 eq("additive public after",V.public_audit_addition.after,H.ident(I.PUBLIC));
 yes("inverse exact original prefix",I.PARENT_FULL.startsWith(prefix.before));
 eq("inverse full forward",prefix.after+I.PARENT_FULL.slice(prefix.before.length)+tail.text,I.FULL);
 yes("inverse exact current prefix",I.FULL.startsWith(prefix.after));
 yes("inverse exact current suffix",I.FULL.endsWith(tail.text));
 eq("inverse full backward",prefix.before+I.FULL.slice(prefix.after.length,I.FULL.length-tail.text.length),I.PARENT_FULL);
 eq("inverse parent identity",V.full_audit.before,H.ident(I.PARENT_FULL));
 eq("inverse selected full identity",V.full_audit.after,H.ident(I.FULL));
 eq("no parent mathematical edit",V.mathematical_changes_to_parents,0);
 eq("no private donor copies",V.private_copies,0);
 for(const r of V.unchanged_sources)eq("unchanged exact source "+r.role,H.ident(I["OWNER_"+r.role]),r.identity);
 function fields(s){
  let rest=s.trim(),out=[];
  for(;;){if(/^[∀∃]/u.test(rest)){out.push(rest);return out;}
   const pos=P.top(rest,"∧");if(pos<0){out.push(rest);return out;}
   out.push(rest.slice(0,pos).trim());rest=rest.slice(pos+1).trim();
  }
 }
 for(const d of pub.filter(d=>d.kind==="def"))eq("quantifier-preserving fields "+d.name,fields(d.body),U.new_predicate_fields[d.name]);
 eq("scope whole existential count",fields(D.UniformEndpointAt.body).length,1);
 eq("scope whole trace forall",fields(D.ClusterTrace.body).length,2);
 eq("scope old frame plus whole existential",fields(D.ClusterResolutionData.body).length,13);
 eq("same-supply exact input binder",U.inputs,D.cluster_to_classified_terminal.binders);
 eq("same-supply fixed words and j",U.same_parameters,["W","P","q","h","p","g","u","v","j"]);
 eq("same-supply full ten macro mappings",U.macro_families.length,10);
 for(const family of U.macro_families)eq("same-supply macro owner "+family.index,H.ident(I["OWNER_"+family.source_role]),family.source);
 for(const [key,body]of Object.entries(extra.peers)){
  const pc=JSON.parse(body);eq("dependency selected same source "+key,pc.selected.source,H.ident(sourceI[key]));
  for(const m of pc.members)eq("whole dependency member "+key+"/"+(m.path??m.key),H.ident(m.body),m.identity);
  yes("dependency source-only status "+key,/UNCOMPILED/.test(pc.status));
 }
 const h11Peer=JSON.parse(I.H11_PEER);
 yes("H11 exact closed dependency source",JSON.stringify(h11Peer.selected).includes(H.ident(I.OWNER_H11).git_blob));
 yes("H11 source-only status",/UNCOMPILED/.test(h11Peer.status));
 eq("graph used only as held scope",H.ident(I.GRAPH).git_blob,"c7cbf973cbcbba1db78eb665ad82c50c823e5d25");
 const ah=JSON.parse(M["HISTORY.json"].body);
 eq("author source remained literal",ah.selected_source_unchanged,true);
 eq("prepublication audit draft scope",ah.audit_unpublished_draft.status,"COMPUTED_ONLY_NOT_PUBLISHED");
 eq("author observer errors retained",ah.observer_errors.length,3);
 eq("author no source trial",ah.source_trials,[]);
 eq("published author report reproduction",authorObserved.byte_exact,true);
 eq("published author check totals",[authorObserved.checks,authorObserved.passed,authorObserved.failed],[2717,2717,0]);
 const failed=checks.filter(c=>!c.pass);
 return {schema:"p196.independent.cluster.full-review.v1",status:failed.length?"FINDINGS":"PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED",checks:checks.length,passed:checks.length-failed.length,failed:failed.length,failures:failed,results:checks,counts:{public:inv(pb),full:inv(fb),own_declarations:ds.length,imported_public:A.owner_contracts.length,inputs:Object.keys(IM.inputs).length,author_members:C.members.length},qualification:"Deterministic source/API/custody comparisons plus separately recorded mathematical inspection. No Lean parser, elaborator, kernel or axiom-query execution.",execution:{native:0,host:0,provider:0,ref:0,enumeration:0}};
}