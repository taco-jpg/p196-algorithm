"use strict";
function verifyFirstZeroSecondIncoming(input,U){
  if(!U)throw new Error("Pass pinned P196RawDataBytes");
  const checks=[];
  function ck(name,p,detail){checks.push({name,pass:!!p,detail:detail===undefined?null:detail});if(!p)throw new Error("FAIL: "+name);}
  function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}
  function id(s){return U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes));}
  function idok(s,x){return same(id(s),x);}
  function im(s){return [...s.matchAll(/^import ([A-Za-z0-9_.]+)$/gm)].map(x=>x[1]);}
  function header(s){const m=/^theorem ([A-Za-z0-9_]+)\n/m.exec(s);if(!m)throw new Error("Theorem");const e=s.indexOf(" := by",m.index);if(e<0)throw new Error("Boundary");return s.slice(m.index,e);}
  function caller(h){let p=0,b=0;for(let i=h.indexOf("\n");i<h.length;i++){const c=h[i];if(c==="(")p++;else if(c===")")p--;else if(c==="[")b++;else if(c==="]")b--;if(c===":"&&p===0&&b===0)return h.slice(h.indexOf("\n"),i);}throw new Error("Caller");}
  function cons(s){const l=s.split("\n").find(x=>x.startsWith("  exact ⟨hPrior, hAge, hFirst, d,"));return l.slice(l.indexOf("⟨")+1,l.lastIndexOf("⟩")).split(",").map(x=>x.trim());}
  function step(s,t){if(s.slice(t.position,t.position+t.old.length)!==t.old)throw new Error("Span");return s.slice(0,t.position)+t.new+s.slice(t.position+t.old.length);}
  ck("complete source input schema",input.schema==="p196-first00-second-incoming-complete-input-v1");
  ck("utility exact",idok(input.byte_utility.raw,input.byte_utility.identity)&&input.byte_utility.identity.computed_git_blob==="1d78ea55b85fed2cc301e3a398b0a5569ad07dfa");
  const af=new Map(input.artifacts.map(x=>[x.role,x]));
  const api=JSON.parse(af.get("api").body),types=JSON.parse(af.get("types").body),cl=JSON.parse(af.get("closure").body);
  ck("new scope one full18",api.modules===1&&api.full_endpoints===1&&api.explicit_arguments===18);
  ck("no runtime authority",api.status==="SOURCE_ONLY_UNCOMPILED"&&cl.native===null&&cl.base===null);
  ck("all56 source bodies",input.sources.length===56);
  const src=new Map();
  for(const s of input.sources){ck("exact source "+s.module,idok(s.body,{bytes:s.bytes,computed_git_blob:s.computed_git_blob,sha256:s.sha256}));ck("literal imports "+s.module,same(im(s.body),s.imports));if(src.has(s.module))throw new Error("Duplicate module");src.set(s.module,s);}
  ck("five artifact bodies",input.artifacts.length===5&&input.artifacts.every(x=>idok(x.body,x.identity)));
  ck("complete inverse bytes",idok(input.inverse.raw,input.inverse.identity));
  const inv=JSON.parse(input.inverse.raw);
  ck("five complete creation pairs",inv.creation_pairs.length===5);
  for(const p of inv.creation_pairs){ck("complete creation "+p.path,idok(p.before,p.before_identity)&&idok(p.after,p.after_identity)&&step(p.before,p.forward)===p.after&&step(p.after,p.inverse)===p.before);const a=input.artifacts.find(x=>x.path===p.path);ck("creation selects materialized body "+p.path,!!a&&a.body===p.after);}
  ck("four full transformations",inv.transforms.length===4);
  for(const x of inv.transforms)ck("exact derivation "+x.name,idok(x.before,x.before_identity)&&idok(x.after,x.after_identity)&&step(x.before,{position:x.position,old:x.old,new:x.new})===x.after&&step(x.after,x.inverse)===x.before);
  const target=api.targets[0],source=src.get(target.module).body,audit=af.get("full_imported_audit").body;
  const parent=src.get("P196.Actual196NongrowthAdjacency.ZeroGapOriginal88OldestFirstZeroIncomingProfile");
  const donor=src.get("P196.Actual196NongrowthAdjacency.ZeroGapOriginal88OldestFirstZeroProfile");
  const generic=src.get(api.reused_generic.module);
  ck("exact frozen191 parent",parent.computed_git_blob==="232dd69b574ef12e153fe33726964e8eb8386054");
  ck("exact Root generic10 source",generic.computed_git_blob==="7f02c829845d8689d43cb945b260cedc7d312fee");
  ck("exact Root generic10 audit",idok(input.generic_audit.raw,input.generic_audit.identity)&&input.generic_audit.identity.computed_git_blob==="be71d478c99c17e462d083141c6da5f416c3cbfd");
  ck("Root source unchanged",same(api.reused_generic.source,input.generic_source_identity)&&same(inv.unchanged_supplier.source,input.generic_source_identity));
  ck("Root audit unchanged",same(api.reused_generic.audit,input.generic_audit.identity)&&same(inv.unchanged_supplier.audit,input.generic_audit.identity));
  ck("full actual public header",header(source)===target.full_public_header);
  ck("full18 caller literal",caller(header(parent.body))===caller(target.full_public_header)&&target.arity===18&&target.explicit_arguments.length===18);
  ck("same explicit caller names",same(target.explicit_arguments.map(x=>x.name),["t","K","e13","f13","u17c","v17c","w17c","H17c","x13","p14c","q15c","r16c","a17c","hK","hRows","he","hPrefix","hwOne"]));
  ck("complete imported example",audit.includes(target.full_imported_header+" := by"));
  ck("exact full18 imported application",audit.includes("exact @"+target.endpoint+"\n    "+target.explicit_arguments.map(x=>x.name).join(" ")));
  ck("full endpoint print",audit.includes("#print axioms "+target.endpoint));
  ck("type metadata literal",types.types.length===1&&types.types[0].full_public_header===target.full_public_header&&types.types[0].full_imported_header===target.full_imported_header&&same(types.types[0].explicit_arguments,target.explicit_arguments));
  ck("one public theorem",((source.match(/^theorem /gm))||[]).length===1);
  ck("one copied canonical helper",((source.match(/^private theorem /gm))||[]).length===1);
  const hs=donor.body.indexOf("private theorem canonical_step_pair_predecessor"),he=donor.body.indexOf("\ntheorem original88_",hs),helper=donor.body.slice(hs,he);
  ck("entire canonical helper literal",helper===inv.canonical_helper.complete_body&&idok(helper,inv.canonical_helper.identity)&&source.includes(helper));
  ck("no new proof escape",!/\b(sorry|admit|native_decide|by_contra)\b/.test(source)&&!/^axiom\b/m.test(source));
  ck("ordinary options",source.includes("set_option autoImplicit false")&&source.includes("set_option Elab.async false")&&source.includes("set_option maxHeartbeats 4000000"));
  const before=cons(parent.body),after=cons(source);
  ck("old191 constructor",before.length===194&&same(before.slice(0,3),["hPrior","hAge","hFirst"]));
  ck("all old191 terms literal",after.length===217&&same(after.slice(0,before.length),before));
  const extra=["r","R","s","S","hrCan","hrAdm","hrWidth","hrJoin","hsCan","hsAdm","hsWidth","hsJoin","hRLarge","hSLarge","hRZ","hSR","hrNG","hsG","hClock","hRSeven","hRCoefficients","hRLowEight","hRHighEight"];
  ck("exact23 new terms",same(after.slice(before.length),extra));
  ck("old entire type literal prefix",inv.transforms[0].before===header(parent.body)&&inv.transforms[1].before===inv.transforms[0].after&&inv.transforms[1].after===target.full_public_header&&inv.transforms[1].position===inv.transforms[1].before.length-3&&inv.transforms[1].old==="");
  ck("same16 plus4 actual witnesses",same(api.preserved_parent.same_witnesses,["d","p","e","f","q","v","V","a","b","c","h","i","u","U","z","Z"])&&same(api.extension.new_witnesses,["r","R","s","S"])&&api.extension.total_witnesses===20);
  ck("191 to214 only",api.preserved_parent.selected_terms===191&&api.extension.selected_terms===214&&api.extension.appended_terms===23&&api.extension.new_caller_premises===0);
  ck("retained late110 used",source.includes("have hLate : 110 ≤ t := hRetained158"));
  ck("retained canonical z used",source.includes("have hzStep : Canonical (step (orbit 196 (t-24))) z Z := by\n    rw [hStepR]\n    exact hRetained175"));
  ck("first exact time identity",source.includes("have hTimeR : (t-24)+1 = t-23 := by omega"));
  ck("second exact time identity",source.includes("have hTimeS : (t-25)+1 = t-24 := by omega"));
  ck("first actual orbit step",source.includes("(LychrelCertificates.orbit_add 196 (t-24) 1).symm")&&source.includes("simpa only [hTimeR] using h"));
  ck("second actual orbit step",source.includes("(LychrelCertificates.orbit_add 196 (t-25) 1).symm")&&source.includes("simpa only [hTimeS] using h"));
  ck("positive first actual predecessor",source.includes("canonical_step_pair_predecessor (orbit 196 (t-24)) z Z\n      (DecimalDigits.orbit_positive 196 (by decide) (t-24)) hzStep"));
  ck("positive second actual predecessor",source.includes("canonical_step_pair_predecessor (orbit 196 (t-25)) r R\n      (DecimalDigits.orbit_positive 196 (by decide) (t-25)) hrStep"));
  ck("exact first physical join",source.includes("have hrJoin : ∀ j, j < Z → nextColumns (columnSum r R) R j = columnSum z Z j := by\n    intro j hj\n    exact (hzr j hj).symm"));
  ck("exact second physical join",source.includes("have hsJoin : ∀ j, j < R → nextColumns (columnSum s S) S j = columnSum r R j := by\n    intro j hj\n    exact (hrs j hj).symm"));
  ck("output room from actual width",source.includes("have hOutWidth : 7 ≤ nextWidth (columnSum r R) R := by\n    rw [hrWidth]\n    omega"));
  for(let i=0;i<7;i++)ck("same target column "+i,source.includes("hrJoin "+i+" (by omega)"));
  ck("uses complete retained z coefficients",source.includes("    exact hZCoefficients"));
  const app="two_incoming_two_eleven_one_six_two_four_twelve_profile\n      (columnSum s S) (columnSum r R) S R\n      hsAdm hrAdm hsWidth hsJoin hOutWidth hrHead";
  ck("exact generic10 application once",source.split(app).length===2&&api.reused_generic.full_arity===10&&api.reused_generic.calls===1);
  ck("clock result kept whole",source.includes("obtain ⟨hClock,hRSeven,hRCoefficients,hRLowEight,hRHighEight⟩ := hIncoming")&&target.full_public_header.includes("TwoElevenIncomingClockProfile (columnSum s S) (columnSum r R) S R"));
  ck("correct clock width projection",source.includes("have hSR : S+1 = R := hClock.2.2.1"));
  ck("correct growing projection",source.includes("have hsG : carry (columnSum s S) S = 1 := hClock.2.2.2.1"));
  ck("correct nongrowing projection",source.includes("have hrNG : carry (columnSum r R) R = 0 := hClock.2.2.2.2.1"));
  ck("actual r width equality",source.includes("have hRZ : R = Z := by\n    simpa only [nextWidth, if_pos hrNG] using hrWidth"));
  ck("derived widths23 and22",source.includes("have hRLarge : 23 ≤ R := by omega")&&source.includes("have hSLarge : 22 ≤ S := by omega"));
  ck("retained full r coefficient vector",target.full_public_header.includes("[1,5,10,12,10,11,15]"));
  ck("retained full r low vector",target.full_public_header.includes("[0,0,0,1,1,1,1,1]"));
  ck("retained full r reflected vector",target.full_public_header.includes("[0,0,1,1,1,1,1,1]"));
  ck("complete56/83 graph",cl.nodes.length===56&&cl.edges.length===83&&cl.node_count===56&&cl.edge_count===83&&new Set(cl.topological_order).size===56);
  const pos=new Map(cl.topological_order.map((x,i)=>[x,i]));
  for(const s of input.sources){const n=cl.nodes.find(x=>x.module===s.module);ck("graph source "+s.module,!!n&&n.source.computed_git_blob===s.computed_git_blob&&same(n.imports,s.imports)&&s.imports.every(x=>x==="Std"||pos.has(x)&&pos.get(x)<pos.get(s.module)));}
  const es=input.sources.flatMap(s=>s.imports.filter(x=>x!=="Std").map(x=>s.module+" -> "+x)).sort();
  ck("exact graph edges",same(es,cl.edges.map(x=>x.from+" -> "+x.to).sort()));
  ck("exact accepted clock source",src.get("P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock").computed_git_blob==="5207a3b59edc247497c92b80195729de356335ed");
  ck("clock object boundary literal",api.accepted_clock_object_reported_by_root.git_blob==="87dc779b282f5b7a78249863410da1507b7681fb"&&api.accepted_clock_object_reported_by_root.bytes===941624&&api.accepted_clock_object_reported_by_root.rebuilds===0);
  ck("no native claim",target.native_result===null&&target.object===null&&target.base===null&&api.reused_generic.native_result===null);
  ck("no provider/ref/replay action",input.operations.native===0&&input.operations.provider_intake===0&&input.operations.ref_changes===0&&input.operations.accepted_replay===0);
  return {schema:"p196-first00-second-incoming-author-result-v1",status:"PASS_SOURCE_DATA_ONLY",checks_passed:checks.length,failures:0,scope:{new_sources:1,new_full_endpoints:1,explicit_arguments:18,parent_selected:191,current_selected:214,old_witnesses:16,new_witnesses:4,closure_nodes:56,closure_edges:83},qualification:"Complete source/interface/assembly checks only. Root's generic10 mathematics and historical accepted results are reused, not rerun. No Lean, provider or runtime acceptance is asserted.",checks};
}
