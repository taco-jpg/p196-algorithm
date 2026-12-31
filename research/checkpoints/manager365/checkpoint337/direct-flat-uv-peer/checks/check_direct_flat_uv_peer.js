function checkDirectFlatUVPeer(I,M,T) {
 const {H,P}=Function(T)();
 const rows=[];
 const norm=s=>P.scanLean(s).replace(/\s+/g," ").trim();
 const exact=(name,a,b)=>rows.push({name,pass:JSON.stringify(a)===JSON.stringify(b),actual:typeof a==="string"&&a.length>180?H.ident(a):a,expected:typeof b==="string"&&b.length>180?H.ident(b):b});
 const yes=(name,v)=>rows.push({name,pass:!!v});
 const clean=s=>s.slice(0,P.scanLean(s).trimEnd().length).trimEnd();
 const idEq=(name,s,id)=>{const a=H.ident(s);exact(name+" bytes",a.bytes,id.bytes);exact(name+" SHA256",a.sha256,id.sha256);exact(name+" Git blob",a.git_blob,id.git_blob);};
 for(const [role,id] of Object.entries(M.inputs))idEq("frozen "+role,I[role],id);
 idEq("independent reader helper",T,M.reader);
 const A=JSON.parse(I.API),V=JSON.parse(I.INVERSE),U=JSON.parse(I.SUPPLY);
 const own=[...I.SOURCE.matchAll(/^(?:private\s+)?(?:def|theorem)\s+(\w+)/gm)].map(x=>P.apiDecl(I.SOURCE,x[1],M.inputs.SOURCE.git_blob));
 exact("all selected declarations",own.map(x=>x.name),["Cell","cell_equal_outgoing_of_output_ne_nine","pair_inverse","EightSeventeenUVAt","true_uv_eight_seventeen_inverse","direct_flat_uv_inverse"]);
 exact("all selected arities",own.map(x=>x.arity),[6,8,14,5,7,10]);
 const D=Object.fromEntries(own.map(d=>[d.name,d]));
 for(const d of own){
  const a=[...A.public,...A.private].find(a=>a.name===d.name);
  yes("selected API present "+d.name,!!a);
  if(!a)continue;
  for(const k of ["header","binders","type","args","arity","qualified","kind"])exact("selected API "+d.name+" "+k,d[k],a[k]);
  for(const k of ["body","declaration"])exact("selected executable declaration "+d.name+" "+k,clean(d[k]),clean(a[k]));
 }
 for(const a of A.used_public){
  const d=P.apiDecl(I[a.input],a.name,M.inputs[a.input].git_blob);
  for(const k of ["header","binders","type","args","arity","qualified","kind"])exact("inherited owner "+a.name+" "+k,d[k],a[k]);
  for(const k of ["body","declaration"])exact("inherited executable declaration "+a.name+" "+k,clean(d[k]),clean(a[k]));
  idEq("inherited owner identity "+a.name,I[a.input],a.source_identity);
 }
 for(const a of A.primitive_used){
  exact("primitive exact owner offset "+a.qualified,I.FOUNDATION.slice(a.offset,a.offset+a.declaration.length),a.declaration);
  idEq("primitive source "+a.qualified,I.FOUNDATION,a.source_identity);
 }
 const carry=A.primitive_used.find(a=>a.name==="carry");
 exact("canonical carry qualification",carry.qualified,"DecimalDigits.carry");
 exact("canonical carry exact equation",clean(carry.declaration),"def carry (q : Nat → Nat) : Nat → Nat\n  | 0 => 0\n  | i + 1 => (q i + carry q i) / 10");
 const pub=P.assertionBlocks(I.PUBLIC),old=P.assertionBlocks(I.PARENT_FULL),full=P.assertionBlocks(I.FULL);
 const queries=s=>[...s.matchAll(/^#print axioms\s+(\S+)/gm)].map(x=>x[1]);
 const counts=bs=>({queries:bs.length,arguments:bs.reduce((sum,b)=>{const x=P.scanLean(b),h=x.slice(0,x.indexOf(":=")).replace(/^example\s*/,"");return sum+P.binderArgs(h.slice(0,P.topColon(h))).length;},0),bodies:bs.filter(b=>{const x=P.scanLean(b),proof=x.slice(x.indexOf(":=")+2);return /\brfl\b/.test(proof)||(/\bconstructor\b/.test(proof)&&/h\.width, h\.columns, h\.carry_bounds, h\.digits/.test(proof));}).length});
 exact("independent public counts",counts(pub),{queries:3,arguments:22,bodies:1});
 exact("independent inherited counts",counts(old),{queries:332,arguments:2897,bodies:186});
 exact("independent full counts",counts(full),{queries:335,arguments:2919,bodies:187});
 exact("source request inventory",queries(I.SOURCE),[]);
 exact("public requests exact",queries(I.PUBLIC),A.public.map(a=>a.qualified));
 exact("full requests preserve order",queries(I.FULL),[...queries(I.PARENT_FULL),...queries(I.PUBLIC)]);
 for(let i=0;i<old.length;i++)exact("complete inherited assertion "+i,full[i],old[i]);
 for(let i=0;i<A.public.length;i++){
  const d=D[A.public[i].name];
  exact("independent entire public assertion "+d.name,norm(pub[i]),norm(P.publicExample(d)));
  exact("appended entire assertion "+d.name,full[old.length+i],pub[i]);
 }
 exact("new source exact inverse",V.source_creation.added_body,I.SOURCE);
 exact("new public exact inverse",V.public_audit_creation.added_body,I.PUBLIC);
 exact("full forward reconstruction",V.full_audit.prefix+I.PARENT_FULL+V.full_audit.suffix,I.FULL);
 exact("full backward reconstruction",I.FULL.slice(V.full_audit.prefix.length,I.FULL.length-V.full_audit.suffix.length),I.PARENT_FULL);
 exact("unchanged parent source",V.unchanged_parent.source,M.inputs.PARENT);
 exact("unchanged parent audit",V.unchanged_parent.full,M.inputs.PARENT_FULL);
 exact("unchanged parent API",V.unchanged_parent.API,M.inputs.PARENT_API);
 exact("literal six-field cell donor",D.Cell.declaration,P.apiDecl(I.ZERO_DONOR,"Cell",M.inputs.ZERO_DONOR.git_blob).declaration);
 const pd=JSON.parse(I.PARENT_PEER_DECISION);
 exact("closed parent source",pd.selected.SOURCE,M.inputs.PARENT);
 exact("closed parent audit",pd.selected.FULL,M.inputs.PARENT_FULL);
 exact("closed parent scope",pd.status,"PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED");
 const has=(name,span)=>yes("source argument "+name+" :: "+span,norm(D[name].declaration).includes(norm(span)));
 exact("generic cut result",D.cell_equal_outgoing_of_output_ne_nine.type,"lo = h");
 for(const span of ["by_cases small : x ≤ 8","by_cases nine : x = 9","have lowBit : lo = l","have backBit : h = bi","have opposite : l + bi = 1","have outputNine : y = 9","exact False.elim (notNine outputNine)","have high : 10 ≤ x"])has("cell_equal_outgoing_of_output_ne_nine",span);
 yes("V9 exclusion before applying U cell",D.pair_inverse.body.indexOf("have vNotNine")<D.pair_inverse.body.indexOf("have uOut"));
 has("pair_inverse","cell_equal_outgoing_of_output_ne_nine V Q b n vl vi vc qNotNine");
 has("pair_inverse","cell_equal_outgoing_of_output_ne_nine U V a m ul ui uc vNotNine");
 has("pair_inverse","have lowBit : vl = b");
 has("pair_inverse","have backBit : n = vi");
 for(const span of [
  "Q = 8 ∧ b = 0 ∧ V = 4 + 10 * n ∧ U + a = 2 + 5 * n + 10 * m ∧ ui = a ∧ vi = 0",
  "Q = 8 ∧ b = 1 ∧ V = 3 + 10 * n ∧ U = 1 + 5 * n + 10 * m ∧ ui + a = 1 ∧ vi = 1",
  "Q = 17 ∧ V = 8 + 10 * n ∧ U + a = 4 + 5 * n + 10 * m ∧ ui = a ∧ vi + b = 1"
 ])has("pair_inverse",span);
 exact("generic complete supplied arguments",D.true_uv_eight_seventeen_inverse.args,["W","u","v","q","i","supplied","qModes"]);
 exact("direct complete supplied arguments",D.direct_flat_uv_inverse.args,["W","P","q","h","p","g","u","v","i","supplied"]);
 has("true_uv_eight_seventeen_inverse","refine ⟨supplied, ?_⟩");
 has("true_uv_eight_seventeen_inverse","rcases supplied with ⟨uc, vc, _wholeBalance⟩");
 has("true_uv_eight_seventeen_inverse","(carry u i) (carry v i) (carry u (W - i)) (carry v (W - i))");
 has("true_uv_eight_seventeen_inverse","(carry u (i + 1)) (carry u (W - (i + 1))) (carry v (i + 1)) (carry v (W - (i + 1))) uc vc qModes");
 has("true_uv_eight_seventeen_inverse","⟨ab, bb, mb, nb, ulb, vlb, uib, vib, up.1, up.2.1, up.2.2⟩");
 yes("whole TrueUV retained first",norm(D.EightSeventeenUVAt.body).startsWith("TrueUVAt W u v q i ∧"));
 for(const span of ["carry u i ≤ 1","carry v i ≤ 1","carry u (W - i) ≤ 1","carry v (W - i) ≤ 1","carry u (i + 1) ≤ 1","carry v (i + 1) ≤ 1","carry u (W - (i + 1)) ≤ 1","carry v (W - (i + 1)) ≤ 1","carry u (i + 1) = carry u (W - i)","carry v (i + 1) = carry v (W - i)"])has("EightSeventeenUVAt",span);
 exact("complete predicate body",D.EightSeventeenUVAt.body,U.complete_predicate.body);
 exact("same public supply",U.public_arguments,A.public.map(d=>({name:d.name,binders:d.binders,args:d.args,arity:d.arity,type:d.type})));
 has("direct_flat_uv_inverse","H4NineAt W P q h p g u v i 8 9 9 0 1 0 1 ∧ EightSeventeenUVAt W u v q i");
 has("direct_flat_uv_inverse","supplied.2.1.2.2.1");
 has("direct_flat_uv_inverse","supplied.2.2.2.2.1");
 exact("same source direct import",I.SOURCE.match(/^import .+$/gm),["import P196.Direct196Nongrowth.TwoEntryReversedHFourTransport"]);
 const masked=P.scanLean(I.SOURCE);
 yes("no proof escape",!/\b(?:sorry|admit|axiom|native_decide|unsafe|run_tac|elab)\b/.test(masked));
 yes("no independent case enumeration",!/\b(?:interval_cases|decide|native_decide)\b/.test(masked));
 yes("no substituted old phase or selected witness",!/\b(?:TenCarryPhaseAt|TenPhaseMiddleAt|OneTenMiddleAt|Classical\.choose|Nat\.find)\b/.test(masked));
 exact("no added width age guard assumptions",U.supply.new_width_age_guard_hypotheses,0);
 exact("no added ancestor",U.supply.new_ancestors,0);
 exact("no selected exit",U.supply.new_selected_exits,0);
 const authorIM=JSON.parse(I.AUTHOR_INPUT_MAP);
 const authorI=Object.fromEntries(Object.keys(authorIM.inputs).map(k=>[k,I[k]]));
 const AH=Function(I.AUTHOR_HELPER_H)(),AS=Function(I.AUTHOR_HELPER_S)(),AP=Function(I.AUTHOR_HELPER_P)();
 const G=Function(I.GENERATOR+";return buildDirectFlatUVAudits;")();
 const selected=Function(I.AUTHOR_CHECKER+";return checkDirectFlatUV;")()(AH,AS,AP,authorI,authorIM,G);
 const initial=Function(I.AUTHOR_INITIAL_CHECKER+";return checkDirectFlatUV;")()(AH,AS,AP,authorI,authorIM,G);
 exact("author selected complete report bytes",JSON.stringify(selected,null,2)+"\n",I.AUTHOR_REPORT);
 exact("author selected check result",[selected.total,selected.passed,selected.failed.length],[1689,1689,0]);
 exact("author initial complete report bytes",JSON.stringify(initial,null,2)+"\n",I.AUTHOR_INITIAL_REPORT);
 exact("author original observed failures",initial.failed.map(x=>x.name),["closed parent source","closed parent full audit"]);
 exact("author initial counts",[initial.total,initial.passed],[1689,1687]);
 const built=G(AS,I.SOURCE,I.PARENT_FULL);
 exact("author generator exact public",built.public,I.PUBLIC);
 exact("author generator exact full",built.full,I.FULL);
 return {schema:"p196.manager365.direct-flat-uv.peer-check-report.v1",status:"SOURCE_API_DATA_ONLY_UNCOMPILED",total:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass),checks:rows,execution:{lean:0,native:0,host:0,provider:0,enumeration:0}};
}