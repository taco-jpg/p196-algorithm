"use strict";
function verifyOriginal88GuardedFifthZero(I){
 const U=Function(I.byte_utility.raw+"\nreturn P196RawDataBytes;")(),checks=[],cache=new Map();
 const id=s=>{if(!cache.has(s))cache.set(s,U.rawIdentity(U.utf8Encode(s)));return cache.get(s);};
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),count=(s,t)=>s.split(t).length-1;
 const check=(name,pass)=>checks.push({name,pass:!!pass});
 const match=(s,p)=>{const r=id(s);return r.computed_git_blob===p.git_blob&&(p.bytes===undefined||p.bytes===r.bytes)&&(p.sha256===undefined||p.sha256===r.sha256);};
 check("author schema",I.schema==="p196-original88-guarded-fifth-zero-author-input-v1"&&I.author==="/root/current_gaps");
 check("fixed byte utility",id(I.byte_utility.raw).computed_git_blob==="61094a018a439ca09337395e61977ffd1612c009");
 check("fixed parser",id(I.parser.raw).computed_git_blob==="0daae3184d2dd54242b3e6543422bcaab0e2d98e");
 const P=Function(I.parser.raw+";return {declaration,parseExpression,flattenRight,normalized,maskComments};")();
 const files=I.files,s=files.source.content,ns="P196.Actual196NongrowthAdjacency.ZeroGapOriginal88RetainedDonorFifthZero",name="original88_retained_donor_fifth_zero_of_first_bit_zero";
 const d=P.declaration(s,name),c=P.declaration(I.parent.context_audit.content.replace(/^example/m,"theorem context"),"context");
 const api=JSON.parse(files.api.content),types=JSON.parse(files.types.content),graph=JSON.parse(files.closure.content),contract=JSON.parse(files.contract.content);
 check("seven complete files",Object.keys(files).length===7);
 for(const [key,r]of Object.entries(files))check("exact file "+key,match(r.content,r));
 check("selected source254eb",files.source.git_blob==="254eb6011bb13c1f810802806d08f833a73cbe79");
 check("selected full18 audit057008",files.audit.git_blob==="05700842f2537906fcd29b5677f8362b461a5358");
 for(const [key,r]of Object.entries(I.parent))check("exact supplied parent "+key,match(r.content,r));
 check("parent independent index223",match(I.parent_independent_review.index_raw,I.parent_independent_review.index_pin)&&I.parent_independent_review.index_pin.git_blob==="9b0e10d45127b3481a96bcb1bfaa0c8eb62e7e19");
 check("parent independent detailed review",match(I.parent_independent_review.review_raw,I.parent_independent_review.review_pin));
 const inverse=I.complete_inverse;
 check("whole inverse identity",match(JSON.stringify(inverse,null,2)+"\n",I.complete_inverse_identity));
 check("seven complete creation pairs",inverse.files.length===7&&inverse.files.every(r=>r.before===""));
 let stageCount=0;
 function verifyPair(pair){
   let forward=pair.before;
   for(const st of pair.stages){check("forward exact span "+pair.label+"/"+stageCount,forward.slice(st.at,st.at+st.before.length)===st.before);forward=forward.slice(0,st.at)+st.after+forward.slice(st.at+st.before.length);stageCount++;}
   check("whole forward "+pair.label,forward===pair.after);
   let backward=pair.after;
   for(const st of [...pair.stages].reverse()){check("inverse exact span "+pair.label+"/"+st.at,backward.slice(st.at,st.at+st.after.length)===st.after);backward=backward.slice(0,st.at)+st.before+backward.slice(st.at+st.after.length);}
   check("whole inverse "+pair.label,backward===pair.before);
 }
 for(const p of inverse.files){verifyPair({...p,label:p.path});check("creation equals selected file "+p.role,files[p.role].content===p.after&&id(p.after).computed_git_blob===p.after_git_blob&&id(p.before).computed_git_blob===p.before_git_blob);}
 for(const p of inverse.header_correspondences)verifyPair(p);
 check("ten positioned creation/header stages",stageCount===10&&inverse.counts.creation_header_stages===10&&inverse.counts.creation_header_positions===10);
 check("literal prefix projection retained",inverse.literal_correspondences.length===1&&s.includes(inverse.literal_correspondences[0].body)&&I.parent.context_audit.content.includes(inverse.literal_correspondences[0].body));
 const diff=inverse.dependency_comparison;
 check("historical definition exact",id(diff.before).computed_git_blob==="babc3348d95c38e983c948a7913ece850b6a7bda");
 check("selected definition exact",id(diff.after).computed_git_blob==="f2aad2f5d25ad127ae23d4f9fe4b6f4af24596d4");
 check("sole selected dependency premise difference",count(diff.before,diff.old_span)===1&&diff.before.replace(diff.old_span,diff.new_span)===diff.after&&diff.selection_only&&!diff.old_packet_mutation);
 const oldDef=P.declaration(diff.before,"DonorNongrowingRows","def"),newDef=P.declaration(diff.after,"DonorNongrowingRows","def");
 check("donor definition literal",oldDef.header===newDef.header&&oldDef.proof===newDef.proof);
 check("one public endpoint",same([...P.maskComments(s).matchAll(/^theorem\s+(\w+)/gm)].map(m=>m[1]),[name]));
 check("full18 exact original caller prefix",d.prefix.replace("theorem "+name,"theorem context")===c.prefix);
 check("eighteen actual callers",d.arguments.length===18);
 for(let i=0;i<18;i++)check("unchanged caller"+(i+1),same(d.arguments[i],c.arguments[i]));
 check("free u17c original caller",!d.arguments.some(r=>/u17c\s*=\s*0/.test(r.type)));
 check("no new canonical x13 or age premise",!d.arguments.some(r=>/Canonical|≤ t/.test(r.type)));
 check("original complete six-prefix",d.arguments[16].type===c.arguments[16].type&&d.arguments[16].type.includes("[10,4,4,12,2+9*e13,8+9*f13]"));
 const oldFields=P.flattenRight(P.parseExpression(c.result).root,"∧"),fields=P.flattenRight(P.parseExpression(d.result).root,"∧");
 check("fourteen result fields",fields.length===14&&oldFields.length===13);
 for(let i=0;i<13;i++)check("retained literal transport field"+(i+1),fields[i].raw===oldFields[i].raw);
 const guard=fields[13],inner=guard.right;
 check("u0 exists only as new implication",guard.kind==="→"&&P.normalized(guard.left.raw)==="u17c = 0");
 check("same d existential",inner.kind==="∃"&&P.normalized(inner.binder)==="d : Nat → Nat");
 const inside=P.flattenRight(inner.body,"∧");
 check("all thirteen guarded facts",inside.length===13);
 const expectedGuarded=[
 "Canonical (orbit 196 (t-18)) d (((K-1)-1)-1)",
 "Admissible (((K-1)-1)-1) (columnSum d (((K-1)-1)-1))",
 "carry (columnSum d (((K-1)-1)-1)) (((K-1)-1)-1) = 0",
 "nextWidth (columnSum d (((K-1)-1)-1)) (((K-1)-1)-1) = (((K-1)-1)-1)",
 "∀ i, i < (((K-1)-1)-1) → nextColumns (columnSum d (((K-1)-1)-1)) (((K-1)-1)-1) i = columnSum a17c (((K-1)-1)-1) i",
 "[columnSum d (((K-1)-1)-1) 0, columnSum d (((K-1)-1)-1) 1, columnSum d (((K-1)-1)-1) 2, columnSum d (((K-1)-1)-1) 3] = [5,2,7,9]",
 "[carry (columnSum d (((K-1)-1)-1)) 0, carry (columnSum d (((K-1)-1)-1)) 1, carry (columnSum d (((K-1)-1)-1)) 2, carry (columnSum d (((K-1)-1)-1)) 3, carry (columnSum d (((K-1)-1)-1)) 4] = [0,0,0,0,0]",
 "[carry (columnSum d (((K-1)-1)-1)) (((K-1)-1)-1), carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-1), carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-2), carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-3), carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-4)] = [0,0,0,1,1]",
 "e13 = 0","columnSum a17c (((K-1)-1)-1) 4 = 9","columnSum x13 ((K-1)-1) 4 = 2",
 "columnSum d (((K-1)-1)-1) 4 = 9","carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-5) = 1"];
 for(let i=0;i<13;i++)check("guarded exact fact"+(i+1),P.normalized(inside[i].raw)===P.normalized(expectedGuarded[i]));
 const audit=P.declaration(files.audit.content.replace(/^example/m,"theorem audit"),"audit");
 check("whole imported full18 header",audit.header===d.header.replace("theorem "+name,"theorem audit"));
 check("full explicit eighteen audit arguments",files.audit.content.includes("t K e13 f13 u17c v17c w17c H17c x13 p14c q15c r16c a17c\n    hK hRows he hPrefix hwOne"));
 check("audit only endpoint application",count(audit.proof,ns+"."+name)===1&&files.audit.content.includes("#print axioms "+ns+"."+name));
 check("types exact full source header",types.full_header===d.header&&types.full_result===d.result&&same(types.arguments,d.arguments));
 check("types exact imported header",types.imported_example_header===d.header.replace("theorem "+name,"example"));
 check("API full single endpoint",api.endpoints.length===1&&api.endpoints[0].name===ns+"."+name&&api.endpoints[0].full_header===d.header&&api.endpoints[0].explicit_arguments===18);
 check("API exact source audit pins",api.source.git_blob===files.source.git_blob&&api.audit.git_blob===files.audit.git_blob);
 check("full types retain fields",same(types.parent_result_fields,oldFields.map(x=>x.raw))&&same(types.result_fields,fields.map(x=>x.raw))&&same(types.guarded_predecessor_fields,inside.map(x=>x.raw)));
 const counts={same_retained_donor_fifth:17,actual196_ten_four_fifteen_nine_small_fifth_incoming_nine:10,actual196_five_two_seven_nine_fifth_exact_nine:9};
 for(const sup of api.suppliers){const n=sup.endpoint.split(".").pop(),sd=P.declaration(I.source_closure_bodies[sup.module],n);check("supplier whole interface "+n,sup.full_header===sd.header&&sup.explicit_arguments===counts[n]&&sd.arguments.length===counts[n]&&same(sd.arguments,sup.arguments)&&sup.full_result===sd.result);check("single SAME public call "+n,count(d.proof,n)===1);}
 const projected=d.proof.match(/obtain ⟨([\s\S]*?)⟩ := hTransport/);
 check("retained constructor names",projected&&same(projected[1].split(",").map(x=>x.trim()),["hRowsOld","hp14Fourth","hp14Low5","hp14High5","hq15Fourth","hq15Low5","hq15High5","hr16Fourth","hr16Low5","hr16High5","ha17Fourth","ha17Low5","ha17High5"]));
 const donor=d.proof.match(/obtain ⟨([^⟨]*?)⟩ := hRowsCopy/);
 check("all38 donor fields destructured",donor&&donor[1].split(",").length===38);
 for(const n of [
 "have hRowsCopy := hRowsOld","intro huZero","have hvOne : v17c = 1 := by omega",
 "(t-17) a17c (((K-1)-1)-1) ha17 (by omega) ha0 ha1 ha2 ha3 ha4cases",
 "simpa only [show t-17-1 = t-18 by omega] using hdBefore",
 "(t-18) d (((K-1)-1)-1) hd (by omega) hd0 hd1 hd2 hd3",
 "have hdl4 : carry (columnSum d (((K-1)-1)-1)) 4 = 0",
 "have hdh4 : carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-4) = 1",
 "carry_bounded (columnSum d (((K-1)-1)-1)) (((K-1)-1)-1) hdAdm.2.2.1",
 "have htransition := (folded_carry_transition",
 "rw [hindex, hd4, hdh4] at htransition",
 "have hdh5 : carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-5) = 1 := by omega",
 "have hem := folded_emission_no_overflow",
 "rw [hda 4 (by omega), hindex, hd4, hdl4, hdh5] at hem",
 "have heZero : e13 = 0 := by omega",
 "have hxFourth : columnSum x13 ((K-1)-1) 4 = 2 := by omega"
 ])check("reviewed proof binding "+n,s.includes(n));
 check("same d all thirteen returned facts",s.includes("exact ⟨d, hd, hdAdm, hdNG, hdWidth, hda, hdPrefix, hdLow, hdHigh,\n      heZero, ha4nine, hxFourth, hd4, hdh5⟩"));
 check("all original fields and one guarded append",s.includes("exact ⟨hRowsOld, hp14Fourth, hp14Low5, hp14High5,\n    hq15Fourth, hq15Low5, hq15High5, hr16Fourth, hr16Low5, hr16High5,\n    ha17Fourth, ha17Low5, ha17High5, hSelected⟩"));
 const clean=P.maskComments(s);
 for(const t of ["sorry","admit","axiom","unsafe","native_decide","by_contra","norm_num","canonical_exists","representation_next","same_source35_original_rows","source35_selected_nongrowing_donor_fifth_parameter_zero"])check("absent unrequested proof/selector "+t,!new RegExp("\\b"+t+"\\b").test(clean));
 check("ordinary source options",clean.includes("set_option autoImplicit false")&&clean.includes("set_option Elab.async false")&&!/maxHeartbeats|maxRecDepth/.test(clean));
 const imports=raw=>[...raw.matchAll(/^import\s+([^\r\n]+)/gm)].flatMap(m=>m[1].trim().split(/\s+/)),seen=new Set();
 check("minimal22-node31-edge closure",graph.nodes.length===22&&graph.edges.length===31&&Object.keys(I.source_closure_bodies).length===22);
 for(const row of graph.nodes){const raw=I.source_closure_bodies[row.module];check("source identity "+row.module,match(raw,row));check("literal imports "+row.module,same(imports(raw),row.imports));check("topological source closure "+row.module,row.imports.every(x=>x==="Std"||seen.has(x)));seen.add(row.module);}
 check("complete graph edges",same(graph.edges,graph.nodes.flatMap(n=>n.imports.filter(x=>x!=="Std").map(x=>({from:n.module,to:x})))));
 check("complete topological order",same(graph.topological_order,graph.nodes.map(n=>n.module)));
 check("selected f2aad only",id(I.source_closure_bodies["P196Research82.Source35OriginalRowIdentification"]).computed_git_blob==="f2aad2f5d25ad127ae23d4f9fe4b6f4af24596d4");
 check("no unnecessary old110 consumer",!graph.nodes.some(n=>/SelectedDonorFifthZero$|FourteenParentFifthContext$/.test(n.module)));
 check("frozen6c9d and162c suppliers",id(I.source_closure_bodies["P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthExactNine"]).computed_git_blob==="6c9d1f31a4503fa309e3acdd3f5b0e1990d6cd1d"&&id(I.source_closure_bodies["P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FourteenParentFifthExclusion"]).computed_git_blob==="162c0e54028953aeef280994f16341b405f8f726");
 check("no global12 conclusion",contract.provenance_limits.original12_projection===false&&I.qualification.global12_claim===false);
 check("runtime authority unresolved",graph.runtime_base===null&&graph.native_run===null&&graph.provider_carrier===null&&api.runtime_admission===null&&api.native_run===null);
 check("six mathematical checks recorded",I.mathematical_read.length===6&&I.mathematical_read.every(x=>x.claim&&x.evidence));
 check("source-only operations",Object.values(I.operations).every(x=>x===false)&&I.qualification.source_only&&I.qualification.compiled_dependency_authority===null&&!I.qualification.agent296_existing_entry_review);
 return{status:checks.every(x=>x.pass)?"PASS_SOURCE_ONLY":"FAIL",checks:checks.length,failed:checks.filter(x=>!x.pass),scope:{new_sources:1,full_endpoints:1,explicit_arguments:18,old_donor_fields:38,old_transport_fields:13,retained_callers:18,new_guarded_fields:13,new_top_fields:14,source_nodes:22,source_edges:31},inverse:{complete_creations:7,header_correspondences:2,stages:stageCount,positions:10},native_executed:false,provider_actions:false,results:checks};
}
