function checkDirectFlatUV(H,S,P,I,IM,G){
 const checks=[];
 const norm=s=>P.mask(s).replace(/\s+/g," ").replace(/\s*([(){}\[\]])\s*/g,"$1").trim();
 const brief=v=>{const s=typeof v==="string"?v:JSON.stringify(v);return s&&s.length>220?{identity:H.ident(s),form:typeof v==="string"?"TEXT":"JSON"}:v;};
 const eq=(name,a,b)=>checks.push({name,pass:JSON.stringify(a)===JSON.stringify(b),actual:brief(a),expected:brief(b)});
 const yes=(name,b)=>checks.push({name,pass:!!b});
 const count=(s,t)=>s.split(t).length-1;
 const src=I.SOURCE,ds=S.scan(src),D=Object.fromEntries(ds.map(d=>[d.name,d]));
 const A=JSON.parse(I.API),V=JSON.parse(I.INVERSE),U=JSON.parse(I.SUPPLY);
 const pub=P.blocks(I.PUBLIC),old=P.blocks(I.PARENT_FULL),full=P.blocks(I.FULL);
 const ns="Direct196Nongrowth.TwoEntryDirectFlatUVInverse";
 for(const[k,v]of Object.entries(IM.inputs))eq("exact input identity "+k,H.ident(I[k]),v.identity);
 eq("selected source",A.selected.source,H.ident(src));eq("selected public",A.selected.public,H.ident(I.PUBLIC));eq("selected full",A.selected.full,H.ident(I.FULL));
 eq("source pin",H.ident(src).git_blob,"48a6d9ecae2ee8ae7309814d6c785763efc3c560");
 eq("single direct import",src.match(/^import .+$/gm),["import P196.Direct196Nongrowth.TwoEntryReversedHFourTransport"]);
 eq("literal source options",src.match(/^set_option .+$/gm),["set_option autoImplicit false","set_option Elab.async false"]);
 eq("all selected declarations",ds.map(d=>d.name),["Cell","cell_equal_outgoing_of_output_ne_nine","pair_inverse","EightSeventeenUVAt","true_uv_eight_seventeen_inverse","direct_flat_uv_inverse"]);
 eq("all selected arities",ds.map(d=>d.arity),[6,8,14,5,7,10]);
 const publicDs=ds.filter(d=>!d.private);
 eq("public inventory",publicDs.map(d=>d.name),["EightSeventeenUVAt","true_uv_eight_seventeen_inverse","direct_flat_uv_inverse"]);
 for(const d of ds){
  const a=[...A.public,...A.private].find(a=>a.name===d.name);
  yes("API declaration "+d.name,!!a);if(!a)continue;
  for(const k of ["header","binders","type","body","declaration"])eq("full selected "+d.name+" "+k,d[k],a[k]);
  eq("ordered arguments "+d.name,d.args,a.args);eq("arity "+d.name,d.arity,a.arity);
  if(!d.private)eq("qualified owner "+d.name,d.qualified,a.qualified);
 }
 const inv=b=>({queries:b.length,arguments:b.reduce((s,x)=>s+x.args.length,0),bodies:b.filter(x=>/\brfl\b/.test(x.proof)||(/constructor/.test(x.proof)&&/h\.width, h\.columns, h\.carry_bounds, h\.digits/.test(x.proof))).length});
 eq("public complete counts",inv(pub),{queries:3,arguments:22,bodies:1});
 eq("parent complete counts",inv(old),{queries:332,arguments:2897,bodies:186});
 eq("full complete counts",inv(full),{queries:335,arguments:2919,bodies:187});
 eq("API exact counts",A.counts,{public:inv(pub),parent:inv(old),full:inv(full)});
 eq("full query inventory",full.map(b=>b.query),A.full_query_inventory);
 for(let i=0;i<old.length;i++){
  eq("inherited assertion "+i,full[i].block,old[i].block);
  eq("inherited full binder "+i,full[i].binders,old[i].binders);
  eq("inherited full result "+i,full[i].type,old[i].type);
  eq("inherited axiom request "+i,full[i].query,old[i].query);
 }
 for(let i=0;i<publicDs.length;i++){
  const d=publicDs[i],b=pub[i],f=full[old.length+i];
  eq("new full binder "+d.name,norm(b.binders),norm(d.binders));
  eq("new ordered input "+d.name,b.args,d.args);
  eq("new entire assertion "+d.name,norm(b.type),norm(d.kind==="def"?d.qualified+" "+d.args.join(" ")+" ↔ ("+d.body+")":d.type));
  eq("new exact application "+d.name,norm(b.proof),norm(d.kind==="def"?"exact Iff.rfl":"exact "+d.qualified+" "+d.args.join(" ")));
  eq("new axiom request "+d.name,b.query,d.qualified);
  eq("new appended full assertion "+d.name,f.block,b.block);
  eq("new appended full request "+d.name,f.query,b.query);
  yes("public own namespace visible "+d.name,b.opens.includes(ns));
  yes("full own namespace visible "+d.name,f.opens.includes(ns));
 }
 const cache={};
 for(const a of A.used_public){
  if(!cache[a.input])cache[a.input]=S.scan(I[a.input]);
  const d=cache[a.input].find(d=>d.name===a.name);yes("exact imported source "+a.name,!!d);if(!d)continue;
  eq("import owner identity "+a.name,a.source_identity,H.ident(I[a.input]));
  for(const k of ["header","binders","type","body","declaration"])eq("imported owner "+a.name+" "+k,d[k],a[k]);
  eq("imported owner args "+a.name,d.args,a.args);
  eq("imported owner qualified "+a.name,d.qualified,a.qualified);
  const b=full.find(b=>b.query===d.qualified);yes("imported full request "+a.name,!!b);if(!b)continue;
  eq("imported full binders "+a.name,norm(b.binders),norm(d.binders));
  eq("imported full arguments "+a.name,b.args,d.args);
  eq("imported full assertion "+a.name,norm(b.type),norm(d.kind==="def"?d.qualified+" "+d.args.join(" ")+" ↔ ("+d.body+")":d.type));
  eq("imported full application "+a.name,norm(b.proof).replace(/^exact @/,"exact "),norm(d.kind==="def"?"exact Iff.rfl":"exact "+d.qualified+" "+d.args.join(" ")));
 }
 for(const a of A.primitive_used){
  yes("literal primitive owner "+a.name,I.FOUNDATION.includes(a.declaration));
  eq("primitive source identity "+a.name,H.ident(I.FOUNDATION),a.source_identity);
  const b=full.find(b=>b.query===a.qualified);yes("primitive full request "+a.name,!!b);if(!b)continue;
  eq("primitive complete binders "+a.name,norm(b.binders),norm(a.binders));
  eq("primitive ordered args "+a.name,b.args,a.args);
  if(a.name==="carry")eq("carry recursive body owner",norm(b.type),norm("DecimalDigits.carry q = (fun n => match n with | 0 => 0 | i + 1 => (q i + DecimalDigits.carry q i) / 10)"));
  else eq("primitive full result/body "+a.name,norm(b.type),norm(a.kind==="def"?a.qualified+" "+a.args.join(" ")+" ↔ ("+a.body+")":a.type));
 }
 yes("declared carry owner",!/\bFoldedDecimal\.carry\b/.test(I.FULL));
 yes("no imports after first assertion",I.FULL.indexOf("\nimport ",I.FULL.indexOf("example"))===-1);
 const built=G(S,src,I.PARENT_FULL);
 eq("saved generator public exact",built.public,I.PUBLIC);eq("saved generator full exact",built.full,I.FULL);
 eq("saved generator inverse prefix",built.prefix,V.full_audit.prefix);eq("saved generator inverse suffix",built.suffix,V.full_audit.suffix);
 eq("new source exact creation",V.source_creation.added_body,src);eq("source creation identity",V.source_creation.after_identity,H.ident(src));
 eq("new public exact creation",V.public_audit_creation.added_body,I.PUBLIC);eq("public creation identity",V.public_audit_creation.after_identity,H.ident(I.PUBLIC));
 eq("full additive reconstruction",V.full_audit.prefix+I.PARENT_FULL+V.full_audit.suffix,I.FULL);
 eq("full inverse reconstruction",I.FULL.slice(V.full_audit.prefix.length,I.FULL.length-V.full_audit.suffix.length),I.PARENT_FULL);
 for(const[k,v]of [["source","PARENT"],["full","PARENT_FULL"],["API","PARENT_API"]])eq("unchanged direct parent "+k,V.unchanged_parent[k],H.ident(I[v]));
 const pd=JSON.parse(I.PARENT_PEER_DECISION),pr=JSON.parse(I.PARENT_PEER_RECEIPT),pa=JSON.parse(I.PARENT_API);
 eq("closed parent source",pd.selected.SOURCE,H.ident(I.PARENT));
 eq("closed parent full audit",pd.selected.FULL,H.ident(I.PARENT_FULL));
 eq("closed parent API",pd.selected.API,H.ident(I.PARENT_API));
 eq("closed parent receipt decision",pr.decision,H.ident(I.PARENT_PEER_DECISION));
 eq("closed parent status",pd.status,"PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED");
 eq("direct parent owner module",A.direct_imports[0].module,"P196.Direct196Nongrowth.TwoEntryReversedHFourTransport");
 eq("actual source namespace",I.PARENT.match(/^namespace (.+)$/m)[1],"Direct196Nongrowth.TwoEntryReversedHFourTransport");
 yes("c3ed direct inherited import",I.PARENT.includes("import P196.Direct196Nongrowth.TwoEntryReversedHNineTransport"));
 eq("parent metadata full",pa.selected.full,H.ident(I.PARENT_FULL));
 const donor=S.scan(I.ZERO_DONOR),dc=donor.find(d=>d.name==="Cell");
 eq("literal Cell definition donor",dc.declaration,D.Cell.declaration);
 eq("Cell copy record",A.copied_private,[{name:"Cell",input:"ZERO_DONOR",owner:H.ident(I.ZERO_DONOR),declaration:dc.declaration}]);
 eq("inverse Cell copy record",V.copied_private,A.copied_private);
 eq("inspected9ac module",A.inspected_donor.module,"P196."+I.ZERO_DONOR.match(/^namespace (.+)$/m)[1]);
 for(const a of A.inspected_donor.declarations)eq("complete inspected zero donor "+a.name,a.declaration,donor.find(d=>d.name===a.name).declaration);
 const local=(name,span,label)=>yes("proof evidence "+label,norm(D[name].declaration).includes(norm(span)));
 local("Cell","lo = (x + l) / 10 ∧ h = (x + bi) / 10 ∧ y + 10 * (lo + h) = 2 * x + l + bi","both quotient recurrences and balance");
 eq("generic cut lemma conclusion",D.cell_equal_outgoing_of_output_ne_nine.type,"lo = h");
 eq("generic cut lemma complete premise",D.cell_equal_outgoing_of_output_ne_nine.args,["x","y","l","h","lo","bi","cell","notNine"]);
 for(const s of ["by_cases small : x ≤ 8","by_cases nine : x = 9","have lowBit : lo = l","have backBit : h = bi","have opposite : l + bi = 1","have outputNine : y = 9","exact False.elim (notNine outputNine)","have high : 10 ≤ x"])
  local("cell_equal_outgoing_of_output_ne_nine",s,s);
 const pair=D.pair_inverse.body;
 yes("V inverse before V9 exclusion",pair.indexOf("have vOut")<pair.indexOf("have vNotNine"));
 yes("V9 exclusion before U inverse",pair.indexOf("have vNotNine")<pair.indexOf("have uOut"));
 local("pair_inverse","cell_equal_outgoing_of_output_ne_nine V Q b n vl vi vc qNotNine","V actual cell");
 local("pair_inverse","cell_equal_outgoing_of_output_ne_nine U V a m ul ui uc vNotNine","U actual cell");
 local("pair_inverse","rcases vc with ⟨_cap, bb, nb, vlb, vib, lowV, backV, eqV⟩","V9 actual quotients retained");
 local("pair_inverse","have lowBit : vl = b","V9 ordinary quotient");
 local("pair_inverse","have backBit : n = vi","V9 reflected quotient");
 local("pair_inverse","refine ⟨uOut, vOut, ?_⟩","both genuine output cuts first");
 local("pair_inverse","rcases qModes with eight | seventeen","complete supplied Q split");
 local("pair_inverse","by_cases zero : b = 0","actual b split only");
 for(const s of [
  "Q = 8 ∧ b = 0 ∧ V = 4 + 10 * n ∧ U + a = 2 + 5 * n + 10 * m ∧ ui = a ∧ vi = 0",
  "Q = 8 ∧ b = 1 ∧ V = 3 + 10 * n ∧ U = 1 + 5 * n + 10 * m ∧ ui + a = 1 ∧ vi = 1",
  "Q = 17 ∧ V = 8 + 10 * n ∧ U + a = 4 + 5 * n + 10 * m ∧ ui = a ∧ vi + b = 1"
 ])local("pair_inverse",s,"complete scalar consequence "+s);
 eq("generic actual input order",D.true_uv_eight_seventeen_inverse.args,["W","u","v","q","i","supplied","qModes"]);
 eq("direct actual input order",D.direct_flat_uv_inverse.args,["W","P","q","h","p","g","u","v","i","supplied"]);
 local("true_uv_eight_seventeen_inverse","refine ⟨supplied, ?_⟩","whole TrueUV retained first");
 local("true_uv_eight_seventeen_inverse","rcases supplied with ⟨uc, vc, _wholeBalance⟩","only supplied cells destructured");
 local("true_uv_eight_seventeen_inverse","(carry u i) (carry v i) (carry u (W - i)) (carry v (W - i))","actual a/b/m/n");
 local("true_uv_eight_seventeen_inverse","(carry u (i + 1)) (carry u (W - (i + 1))) (carry v (i + 1)) (carry v (W - (i + 1))) uc vc qModes","actual outgoing/inner cuts");
 local("true_uv_eight_seventeen_inverse","⟨ab, bb, mb, nb, ulb, vlb, uib, vib, up.1, up.2.1, up.2.2⟩","all genuine bounds and full three cases");
 yes("TrueUV is first definition field",norm(D.EightSeventeenUVAt.body).startsWith("TrueUVAt W u v q i ∧"));
 for(const s of ["carry u i ≤ 1","carry v i ≤ 1","carry u (W - i) ≤ 1","carry v (W - i) ≤ 1","carry u (i + 1) ≤ 1","carry v (i + 1) ≤ 1","carry u (W - (i + 1)) ≤ 1","carry v (W - (i + 1)) ≤ 1"])
  local("EightSeventeenUVAt",s,"actual bit bound "+s);
 local("EightSeventeenUVAt","carry u (i + 1) = carry u (W - i)","actual common Uout");
 local("EightSeventeenUVAt","carry v (i + 1) = carry v (W - i)","actual common Vout");
 local("direct_flat_uv_inverse","(supplied : H4NineAt W P q h p g u v i 8 9 9 0 1 0 1)","exact original direct-flat record");
 local("direct_flat_uv_inverse","H4NineAt W P q h p g u v i 8 9 9 0 1 0 1 ∧ EightSeventeenUVAt W u v q i","whole direct-flat result first");
 local("direct_flat_uv_inverse","supplied.2.1.2.2.1","exact original TrueUV projection");
 local("direct_flat_uv_inverse","supplied.2.2.2.2.1","exact original Q alternatives projection");
 eq("one generic inverse application",count(D.direct_flat_uv_inverse.body,"true_uv_eight_seventeen_inverse W u v q i uv qModes"),1);
 eq("same public supply",U.public_arguments,A.public.map(d=>({name:d.name,binders:d.binders,args:d.args,arity:d.arity,type:d.type})));
 eq("whole supplied inverse definition",U.complete_predicate.body,D.EightSeventeenUVAt.body);
 eq("definition binders supplied",U.complete_predicate.binders,D.EightSeventeenUVAt.binders);
 eq("same H4TransportData owner",U.existing_direct_flat_supply.full_owner_definition,S.scan(I.PARENT).find(d=>d.name==="H4TransportData").declaration);
 eq("no new width/age/guard premise",U.supply.new_width_age_guard_hypotheses,0);
 eq("no new ancestor",U.supply.new_ancestors,0);eq("no new exit",U.supply.new_selected_exits,0);
 const masked=P.mask(src);
 yes("no unavailable tactic or selected minimum",!/\bby_contra\b|\bNat\.find\b/.test(masked));
 yes("no admitted/native proof or elaborator",!/\b(?:sorry|admit|axiom|native_decide|unsafe|run_tac|elab)\b/.test(masked));
 yes("no new witness or transport",!/\b(?:Canonical|FirstGReturn|PostReturn|Classical\.choose|previous_columns)\b|reversed_h_to_existing_exit|ten_phase_to_existing_exit/.test(masked));
 yes("no false old-phase assertion",!/\b(?:TenCarryPhaseAt|TenPhaseMiddleAt)\b/.test(masked));
 yes("no case enumerator or interval sweep",!/\b(?:interval_cases|decide|native_decide)\b/.test(masked));
 eq("source query inventory",[...src.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),[]);
 eq("author manual topics",JSON.parse(I.TOPICS).count,27);
 eq("source unchanged after publication",JSON.parse(I.HISTORY).source_edits_after_publication,0);
 for(const[k,v]of Object.entries(A.execution))eq("no execution "+k,v,0);
 return{schema:"p196.295.direct-flat-uv.check-report.v1",status:"SOURCE_DATA_ONLY_UNCOMPILED",total:checks.length,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass),checks};
}
