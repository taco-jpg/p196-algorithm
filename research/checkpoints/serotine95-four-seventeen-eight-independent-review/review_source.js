function reviewSource(i,H,P){
 const checks=[],add=(name,v)=>checks.push({name,pass:!!v}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const s=i.source.content,a=i.audit.content,ds=P(s),pub=ds.filter(x=>!x.private),module=i.config.module,ep=module+".actual196_four_seventeen_eight_incoming_profile",j=n=>JSON.parse(i.docs[n].content),api=j("API_BINDINGS.json"),reuse=j("REUSE_AND_DEPENDENCY_BINDINGS.json"),assembly=j("SOURCE_ASSEMBLY.json"),author=j("AUTHOR_INPUTS.json"),history=j("SAME_HISTORY_DERIVATION.json");
 const pin=(text,p)=>{const x=H(text);return !!p&&x.bytes===p.bytes&&x.sha256===p.sha256&&x.git_blob===(p.git_blob||p.git_blob_sha1);};
 for(const[name,r]of Object.entries({source:i.source,audit:i.audit,donor_four:i.donors.four,donor_ten:i.donors.ten,accepted_four:i.receipts.four,accepted_ten:i.receipts.ten})){
  add("actual whole text "+name,pin(r.content,r.pin)&&r.sha===r.pin.git_blob);
  if(name==="source"||name==="audit"){
   add("paired source origin "+name,r.commit===i.config.pair&&r.path_metadata_bound===true&&r.path_metadata.sha===r.pin.git_blob&&r.path_metadata.size===r.pin.bytes);
   add("author actual paired pin "+name,api[name].commit===r.commit&&api[name].path===r.path&&pin(r.content,api[name]));
  }else add("actual complete donor/receipt path "+name,r.api_sha===r.pin.git_blob);
 }
 for(const[n,r]of Object.entries(i.docs))add("actual immutable documentary text "+n,pin(r.content,r.pin)&&r.sha===r.pin.git_blob&&r.path_metadata.sha===r.pin.git_blob&&r.path_metadata.size===r.pin.bytes);
 add("actual pair commit and tree",i.pair_metadata.sha===i.config.pair&&i.pair_metadata.tree.sha===i.pair_tree_chain[0].sha);
 add("complete pair tree chain",i.pair_tree_chain.length===5&&i.pair_tree_chain.every(x=>x.truncated===false));
 add("exact documentary parent",i.docs_metadata.sha===i.config.docs&&i.docs_metadata.parents.length===1&&i.docs_metadata.parents[0].sha===i.config.pair);
 add("fourteen declarations and thirteen private",ds.length===14&&ds.filter(x=>x.private).length===13&&new Set(ds.map(x=>x.name)).size===14);
 add("single exact public theorem",pub.length===1&&pub[0].name==="actual196_four_seventeen_eight_incoming_profile");
 add("Foundation only direct import",eq(s.match(/^import .+$/gm),["import P196.Foundations.LychrelDigitSums"])&&eq(api.direct_imports,["P196.Foundations.LychrelDigitSums"]));
 add("exact source namespace",(s.match(/^namespace .+$/gm)||[]).join("\n")==="namespace "+module&&s.endsWith("end "+module+"\n"));
 add("fixed explicit source options",["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"].every(x=>s.includes("set_option "+x)));
 add("no proof escape",!/\bsorry\b|\badmit\b|\baxiom\b|\bunsafe\b|native_decide|sorryAx/.test(s));
 add("source axiom print resolves inside namespace",(s.match(/^#print axioms .+$/gm)||[]).join("\n")==="#print axioms "+pub[0].name&&s.lastIndexOf("#print axioms")<s.lastIndexOf("end "+module));
 add("audit imports only current module",(a.match(/^import .+$/gm)||[]).join("\n")==="import "+module);
 add("one complete audit and FQN axiom print",(a.match(/^example\b/gm)||[]).length===1&&(a.match(/^#print axioms .+$/gm)||[]).join("\n")==="#print axioms "+ep);
 const p=pub[0],n=a.indexOf("example"),rt=p.raw_type,at=a.slice(n+7,a.indexOf(":=",n)),args=["k","W","d","hk","hc","hW","h0","h1","h2"];
 add("complete raw source audit equality",rt===at);
 add("raw832 trimmed826",H(rt).bytes===832&&H(rt.trim()).bytes===826);
 add("exact nine argument application",a.includes("exact "+ep+" "+args.join(" "))&&eq(api.argument_order[ep],args)&&api.explicit_argument_counts[ep]===9);
 const maps={full_public_types:{[ep]:rt.trim()},full_expanded_types:{[ep]:at.trim()},raw_public_types:{[ep]:rt},raw_expanded_types:{[ep]:at}};
 for(const[name,map]of Object.entries(maps))add("complete documentary map "+name,eq(api[name],map));
 add("complete equality flags are truthful",api.full_expanded_audit_matches_public_type_byte_for_byte===true&&api.raw_public_and_audit_byte_identical===true);
 const balanced=text=>{const stack=[],op="([{",cl=")]}";for(const ch of text){if(op.includes(ch))stack.push(ch);else if(cl.includes(ch)&&stack.pop()!==op[cl.indexOf(ch)])return false;}return stack.length===0;};
 for(const d of ds)add("balanced full declaration header "+d.name,balanced(d.raw_type));
 add("balanced full audit header",balanced(at));

 const fragments={"positive clock":"(hk : 0 < k)","actual canonical":"(hc : Canonical (orbit 196 k) d W)","W4 premise":"(hW : 4 ≤ W)","width exclusions":"5 ≤ W ∧ W ≠ 6","SAME clock":"Canonical (orbit 196 (k-1)) r W","admissibility":"Admissible W (columnSum r W)","nongrowth":"carry (columnSum r W) W = 0","width join":"nextWidth (columnSum r W) W = W","full join":"nextColumns (columnSum r W) W i = columnSum d W i","prefix":"= [2,8,14]","low cuts":"= [0,0,0,1]","reflected cuts":"= [0,0,1,0]"};
 for(const[name,text]of Object.entries(fragments))add("public scope "+name,rt.includes(text));
 add("width5 retained",!rt.includes("7 ≤ W")&&eq(api.derived_width_restrictions,["5 ≤ W","W ≠ 6"]));
 const wrapper=p.text,ng=ds.find(x=>x.name==="nongrowing_four_seventeen_eight_profile").text;
 add("actual W4 symmetry",wrapper.includes("columnSum_symmetric d W 1")&&wrapper.includes("have hi : W-1-1 = 2")&&wrapper.includes("rw [hi,h1,h2] at hs"));
 add("one actual predecessor selection",wrapper.includes("actual_predecessor k W d hk hc hW5")&&(wrapper.match(/:=\n    actual_predecessor/g)||[]).length===1);
 for(let n=0;n<3;n++)add("same join cell "+n,wrapper.includes("(hcols "+n+" (by omega)).trans h"+n));
 add("same r/L profile",wrapper.includes("(columnSum r L) L ha hL ht0 ht1 ht2"));
 add("safe explicit width equality",wrapper.includes("have hwidth : L = W")&&wrapper.includes("simpa only [nextWidth,if_pos hng] using hstep")&&!/\bsubst\b/.test(wrapper));
 add("typed W6 index collision",wrapper.includes("have hL6 : L = 6 := hwidth.trans hsix")&&wrapper.includes("have hn : carry (columnSum r L) 3 = 0")&&wrapper.includes("simpa only [hL6,Nat.reduceSub] using hh3")&&wrapper.includes("have hfalse : (1 : Nat) = 0 := hl3.symm.trans hn")&&wrapper.includes("cases hfalse"));
 for(const name of ["hprev","ha","hng","hstep","hcols","hprefix","hlow","hhigh"])add("SAME transport "+name,wrapper.includes("simpa only [hwidth] using "+name));
 add("exhaustive bounded modes",ng.includes("by_cases hzero : carry p L = 0")&&ng.includes("carry_bounded p L ha.2.2.1 L (Nat.le_refl L)")&&ng.includes("have hg : carry p L = 1 := by omega"));
 add("same growing exclusion",ng.includes("False.elim (growing_four_seventeen_impossible p L ha hL hg h0 h1)"));
 for(const name of ["ng_0_0_4","ng_0_0_17","ng_0_1_8"])add("literal scalar call "+name,ng.includes(":= "+name));
 add("ten explicit profile conclusions",ng.includes("exact ⟨hng,hp0,hp1,hp2,hl1,hl2,hl3,hh1,hh2,hh3⟩"));
 const expectedNames=["NgCell","ng_cell","GrowingHead","growing_head","growing_emission","same_canonical_columns","actual_predecessor","ng_0_0_4","ng_0_0_17","growing_head_four","growing_four_seventeen_impossible","ng_0_1_8"],donorFacts=[];
 add("exact twelve donor names",reuse.literal_private_declaration_count===12&&eq(reuse.donors.map(x=>x.name),expectedNames));
 for(const d of reuse.donors){
  const key=d.name==="ng_0_1_8"?"ten":"four",origin=i.donors[key],o=P(origin.content).find(x=>x.name===d.name),cur=ds.find(x=>x.name===d.name);
  add("actual donor origin "+d.name,d.origin.commit===origin.commit&&d.origin.path===origin.path&&pin(origin.content,d.origin.source_pin));
  add("complete private body "+d.name,!!o&&!!cur&&o.private&&cur.private&&o.text.trimEnd()===cur.text.trimEnd()&&d.whole.trimEnd()===cur.text.trimEnd());
  add("whole donor pin "+d.name,pin(d.whole,d.pin)&&origin.content.includes(d.whole)&&s.includes(d.whole));
  donorFacts.push({name:d.name,origin:key,pin:d.pin,whole_private_body_exact:true});
 }

 const acceptedFacts=[];
 for(const key of ["four","ten"]){
  const saved=JSON.parse(i.receipts[key].content),review=key==="four"?saved.root_original_transcript_review:saved,records=key==="four"?saved.accepted_modules:saved.accepted,mod=key==="four"?"P196.Actual196NongrowthAdjacency.FourSeventeenFourIncomingProfile":"P196.Actual196NongrowthAdjacency.TenSeventeenNineIncomingProfile",record=records.find(x=>x.module===mod),origin=i.donors[key],stages=review.stages.filter(x=>x.module===mod);
  add("actual saved accepted source "+key,record.status==="STANDALONE_ACCEPTED_MODULE"&&record.source_sha256===origin.pin.sha256&&record.source_bytes===origin.pin.bytes);
  add("three recorded successful stages "+key,record.stage_receipts.length===3&&record.stage_receipts.every(x=>x.status==="PASS")&&stages.length===3&&eq(stages.map(x=>x.kind),["compile","replay","audit"])&&stages.every(x=>x.status==="PASS"&&x.returncode===0&&!x.warning_seen&&!x.interrupted&&!x.timed_out));
  add("saved stage source identities "+key,stages.every(x=>x.source_hashes_before[mod]===origin.pin.sha256&&x.source_hashes_after[mod]===origin.pin.sha256));
  add("same accepted object through stages "+key,stages.every(x=>eq(x.object_hashes_after[mod],record.object))&&stages.slice(1).every(x=>eq(x.object_hashes_before[mod],record.object)));
  add("saved standard allowed axioms "+key,Object.values(record.observed_axioms).every(x=>eq([...x].sort(),["Classical.choice","Quot.sound","propext"])));
  add("truthful original partial cohort "+key,review.checks_failed===0&&review.full_cohort_native_acceptance===false&&review.accepted_module_count===2&&review.failed_stages.length===1);
  const authorRecord=author.accepted_receipts.find(x=>x.module===mod),claim=reuse.accepted_authorities.find(x=>x.module===mod);
  add("whole author accepted input "+key,authorRecord.content===i.receipts[key].content&&authorRecord.commit===i.receipts[key].commit&&authorRecord.path===i.receipts[key].path&&eq(authorRecord.record,record));
  add("actual accepted authority claim "+key,claim.commit===i.receipts[key].commit&&claim.path===i.receipts[key].path&&pin(i.receipts[key].content,claim)&&eq(claim.exact_record,record)&&claim.original_endpoint_requested===false);
  acceptedFacts.push({origin_publication:origin.commit,original_native_head:record.source_commit,original_source_snapshot:record.original_source_packet_commit,source_identity_bound_by_complete_bytes:true,record,receipt:{commit:i.receipts[key].commit,path:i.receipts[key].path,...i.receipts[key].pin},historical_saved_checks:review.checks_passed,current_native_invocations:0});
 }
 add("complete source assembly exact",assembly.ordered_parts.map(x=>x.content).join("")===s&&assembly.reconstructed_source_exact===true);
 for(const part of assembly.ordered_parts)add("whole assembly part "+part.order,pin(part.content,part.pin));
 add("complete audit assembly exact",assembly.complete_audit===a&&pin(a,assembly.audit));
 for(const d of author.donor_sources){const actual=Object.values(i.donors).find(x=>x.commit===d.commit);add("complete author donor input "+d.commit,!!actual&&actual.path===d.path&&actual.content===d.content&&pin(d.content,d.pin));}
 add("all four public donor interfaces inspected",author.inspected_public_interfaces.length===2&&author.inspected_public_interfaces.reduce((n,x)=>n+x.declarations.length,0)===4);
 for(const g of author.inspected_public_interfaces){const actual=Object.values(i.donors).find(x=>x.commit===g.source_commit),decls=P(actual.content).filter(x=>!x.private);for(const d of g.declarations)add("complete donor public type "+d.name,decls.some(x=>x.name===d.name&&x.raw_type===d.raw_type));}
 add("no public proof copies or new scalar work",reuse.public_proof_copies===0&&reuse.new_scalar_proofs===0&&reuse.new_scalar_diagnostics===0&&reuse.old_scalar_or_proof_executions===0);
 add("only two structural compositions",reuse.new_code.length===2&&author.new_scalar_proofs===0&&author.new_scalar_diagnostics===0);
 add("author exact paired source audit",author.source.content===s&&author.audit.content===a);
 add("all eight SAME history fields",history.eight_retained_fields.length===8&&history.predecessor.selection_count===1&&history.predecessor.time==="k-1"&&history.predecessor.mode==="nongrowing");
 add("history retains W5 and excludes W4/W6",eq(history.widths.map(x=>[x.width,x.status]),[[4,"Excluded"],[5,"Retained"],[6,"Excluded"]]));
 const ac=j("AUTHOR_CHECKS.json"),cp=j("CHECKPOINT.json");
 add("separate saved author114 result",ac.checks_passed===114&&ac.checks_failed===0&&ac.checks.length===114&&ac.checks.every(x=>x.passed===true));
 add("current native and parser remain pending",api.native_acceptance===false&&api.lean_parse_verified===false&&reuse.native_acceptance_of_current_module===false&&cp.native_acceptance===false&&cp.lean_parser_execution===false);
 return {checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,module,endpoints:[ep],...maps,explicit_argument_counts:{[ep]:9},argument_order:{[ep]:args},donors:donorFacts,accepted_donor_bindings:acceptedFacts};
}

function reviewPublication(i,H){
 const checks=[],add=(name,v)=>checks.push({name,pass:!!v}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),p=i.publication,c=i.config,r=JSON.parse(p.receipt.content);
 const pin=(text,v)=>{const h=H(text);return h.bytes===v.bytes&&h.sha256===v.sha256&&h.git_blob===v.git_blob;};
 const diff=(a,b)=>{const old=new Map(a.tree.map(x=>[x.path,x])),now=new Map(b.tree.map(x=>[x.path,x]));return [...new Set([...old.keys(),...now.keys()])].flatMap(path=>{const x=old.get(path),y=now.get(path);if(x&&y&&x.sha===y.sha&&x.mode===y.mode&&x.type===y.type)return[];return[{path,status:!x?"added":!y?"removed":"modified",before:x||null,after:y||null}];});};
 add("actual author final sole parent",p.final_metadata.sha===c.final&&p.final_metadata.tree.sha===c.final_tree&&eq(p.final_metadata.parents.map(x=>x.sha),[c.docs]));
 add("exact complete author receipt",pin(p.receipt.content,p.receipt.pin)&&p.receipt.path_metadata.sha===p.receipt.pin.git_blob&&p.receipt.path_metadata.size===p.receipt.pin.bytes);
 const segments=c.prefix.split("/");
 for(let n=0;n<3;n++){
  const d=diff(i.pair_tree_chain[n],i.docs_tree_chain[n]),f=diff(i.docs_tree_chain[n],p.final_tree_chain[n]);
  add("actual documents tree path only "+n,d.length===1&&d[0].path===segments[n]&&d[0].status==="modified");
  add("actual receipt tree path only "+n,f.length===1&&f[0].path===segments[n]&&f[0].status==="modified");
 }
 const docDelta=diff(i.pair_tree_chain[3],i.docs_tree_chain[3]),finalDelta=diff(i.docs_tree_chain[3],p.final_tree_chain[3]),topNames=[...new Set(Object.keys(i.docs).map(x=>x.split("/")[0]))].sort();
 add("exact documentary additions only",docDelta.every(x=>x.status==="added")&&eq(docDelta.map(x=>x.path).sort(),topNames)&&Object.keys(i.docs).length===17&&p.docs_utility_tree.tree.length===3);
 add("paired source subtree unchanged",i.pair_tree_chain[4].sha===i.docs_tree_chain[3].tree.find(x=>x.path==="sources").sha);
 add("actual final sole receipt addition",finalDelta.length===1&&finalDelta[0].status==="added"&&finalDelta[0].path==="PUBLICATION_READBACK.json"&&finalDelta[0].after.sha===p.receipt.pin.git_blob);
 add("author receipt pair identities",r.source_pair.commit===c.pair&&r.source_pair.tree===i.pair_metadata.tree.sha&&eq(r.source_pair.parents,i.pair_metadata.parents.map(x=>x.sha)));
 add("author receipt documents identities",r.documents.commit===c.docs&&r.documents.tree===i.docs_metadata.tree.sha&&eq(r.documents.parents,[c.pair])&&r.documents.source_audit_unchanged===true);
 add("exact19 preceding complete reads",r.complete_file_version_readbacks.length===19&&r.readback_count_before_receipt===19&&r.all_full_text_and_git_identities_exact===true);
 const records=[i.source,i.audit,...Object.values(i.docs)];
 for(const rr of r.complete_file_version_readbacks){const x=records.find(x=>x.commit===rr.commit&&x.path===rr.path);add("actual full author readback "+rr.path,!!x&&pin(x.content,rr)&&rr.full_text_exact===true&&rr.reported_git===rr.git_blob);}
 add("truthful final child contract",r.final_child_contract.only_added_path===c.prefix+"/PUBLICATION_READBACK.json"&&r.final_child_contract.expected_parent===c.docs&&r.final_child_contract.source_and_documents_unchanged===true);
 add("native scope and acceptance unchanged",r.native_accepted===false&&r.genuine_source_approval_inferred===false&&r.current_native_scope_changed===false);
 add("historical author checks separate",r.current_author_static_checks.passed===114&&r.current_author_static_checks.failed===0&&r.current_author_static_checks.serialized_reproduction_exact===true);
 const q=JSON.parse(i.docs["CHECKER_QUALIFICATION.json"].content);add("author checker qualifications preserved without source edit",q.source_changed===false&&!!q.body_delimiter_correction&&!!q.record_selector_corrections);
 return{checks};
}
function verifyCurrentSource(i,H,P){
 const source=reviewSource(i,H,P),publication=reviewPublication(i,H);
 const checks=[...source.checks.map(x=>({section:"source_api_reuse",...x})),...publication.checks.map(x=>({section:"author_publication",...x}))];
 return {...source,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,sections:{source_api_reuse:{passed:source.checks_passed,failed:source.checks_failed},author_publication:{passed:publication.checks.filter(x=>x.pass).length,failed:publication.checks.filter(x=>!x.pass).length}},native_actions:0,original_actions:0,binary_reads:0,ref_actions:0,intake_actions:0,new_scalar_diagnostics:0,accepted_proof_reexecutions:0};
}
