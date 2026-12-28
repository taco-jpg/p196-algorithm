return function inspectFourCutSource(x) {
 const checks=[],eq=(id,actual,expected)=>{const pass=JSON.stringify(actual)===JSON.stringify(expected);checks.push({id,pass,actual,expected});return pass;};
 const ok=(id,b)=>eq(id,b,true),norm=s=>s.replace(/\s+/g," ").trim();
 const s=x.source.raw,a=x.api.data,q=x.request.data,m=x.manifest.data,p=x.prerequisites.data,w=x.witness.data,mp=x.mapping.data,r=x.numeric.data,u=x.reuse.data;
 const six=x.six.raw,core=x.core.raw,dfa=x.dfa.raw,f=x.full.data;
 const section=(s,n,next)=>{const i=s.indexOf("def "+n),j=s.indexOf("def "+next,i+1);if(i<0||j<0)throw Error("section "+n);return s.slice(i,j);};
 const words=t=>[...t.matchAll(/⟨\[\s*([0-9,\s]*)\],\s*(none|some\s+[0-9]+)\s*⟩/g)].map(z=>({pairs:z[1].trim()?z[1].split(",").map(v=>Number(v.trim())):[],center:z[2]==="none"?null:Number(z[2].replace(/^some\s+/,""))}));
 const aa=words(section(s,"acceptedWord","incomingWord")),bb=words(section(s,"incomingWord","segmentStart"));
 const tailText=section(s,"segmentTail","negativeTail"),marks=[...tailText.matchAll(/^\s*\|\s*(0|1|2|_)\s*=>/gm)];
 const tails=marks.map((z,i)=>words(tailText.slice(z.index+z[0].length,i+1<marks.length?marks[i+1].index:tailText.length)));
 const negative=words(s.slice(s.indexOf("def negativeTail"),s.indexOf("theorem forward_segments_checked")));
 const starts=[90,106,120,133],ends=[106,120,133,138],lengths=[16,14,13,5];
 const names=["forward_segments_checked","splice_layout_checked","negative_chain_checked","root_word_requires_acceptance_cut","root_word_requires_state_separation"];
 eq("identity.source",x.source.pin,{bytes:12074,sha256:"ddb43fa6e62cab3aec6802e9cc5621fc68d773f5980bd8e44ad5dc9d8f6ca086",git_blob:"3252e1141d40ab97b58576d92b6211c7f49c1c22"});
 eq("identity.commit",x.commit.data.sha,"f731d66bec1bae721a06b1e07218d92feae0c232");
 eq("identity.root",x.commit.data.tree.sha,"c78842d2f19f32281df8ab6c9d77d7e5f0dbb908");
 eq("identity.parent",x.commit.data.parents.map(v=>v.sha),["8c2dac84a649fa36721ca3b9de509b88dcaa55e4"]);
 eq("identity.owned",x.tree.data.sha,"5d867f2d1b3197048973e2f7c6a67ccabc9e614d");
 eq("identity.not_truncated",x.tree.data.truncated,false);
 const rows=[...m.rows,{path:"source_manifest.json",mode:"100644",...x.manifest.pin}],actual=x.tree.data.tree.filter(v=>v.type==="blob");
 eq("identity.paths",actual.map(v=>v.path).sort(),rows.map(v=>v.path).sort());
 eq("identity.path_count",actual.length,22);
 for(const row of rows){const v=actual.find(v=>v.path===row.path);eq("path."+row.path,{mode:v?.mode,bytes:v?.size,git_blob:v?.sha},{mode:row.mode,bytes:row.bytes,git_blob:row.git_blob});}
 const direct=s.split("\n").filter(v=>v.startsWith("import ")).map(v=>v.slice(7));
 eq("API.direct_import",direct,["P196.FoldedDFAMonitor.NativeRefinements.Current398SixCollisionObstruction0001"]);
 eq("API.namespace",s.match(/^namespace (.+)$/m)?.[1],q.namespace);
 eq("API.theorems",[...s.matchAll(/^theorem\s+(\w+)/gm)].map(v=>v[1]),names);
 eq("API.definitions",[...s.matchAll(/^def\s+(\w+)/gm)].map(v=>v[1]),["rootWord","acceptedWord","incomingWord","segmentStart","segmentTail","negativeTail"]);
 eq("API.prints",[...s.matchAll(/^#print axioms\s+(\w+)/gm)].map(v=>v[1]),names);
 for(const [name,statement]of Object.entries(a.statements)){const i=s.indexOf("theorem "+name),j=s.indexOf(" := by",i);eq("API.statement."+name,norm(s.slice(i,j)),norm(statement));}
 eq("API.endpoints",a.ordered_endpoints,names.map(v=>q.namespace+"."+v));
 eq("API.axiom_declarations",(s.match(/^(?:private\s+)?axiom\s/gm)||[]).length,0);
 eq("API.admissions",(s.match(/\b(?:sorry|admit)\b/g)||[]).length,0);
 eq("API.unsafe_or_native",(s.match(/\b(?:unsafe|native_decide)\b/g)||[]).length,0);
 eq("API.classical",(s.match(/\b(?:classical|Classical)\b/g)||[]).length,0);
 eq("literal.branch_tags",marks.map(v=>v[1]),["0","1","2","_"]);
 eq("literal.accepted_count",aa.length,4);eq("literal.incoming_count",bb.length,4);
 eq("literal.segment_lengths",tails.map(v=>v.length),lengths);eq("literal.negative_length",negative.length,4);
 eq("saved.rows",w.chain.length,142);
 eq("saved.review_status",r.status,"PASS_LENGTH_FIVE398_CURRENT_BATCHES26_31_SAVED_CHAIN_AND_TERMINAL_WITNESS");
 eq("saved.review_comparisons_adopted",r.current_comparisons,889);
 eq("saved.review_witness_pin",r.raw_witness_sha256,x.witness.pin.sha256);
 eq("saved.prefix_adopted",r.exact_reused_Six_prefix_edges,90);
 eq("saved.new_rows",r.new_edges_outside_Six_supplier,52);
 eq("saved.boundaries",w.aliasLinks.map(v=>v.beforeImplication),ends);
 eq("mapping.aliases",mp.aliases,w.aliasLinks);
 eq("mapping.intervals",mp.segments.map(v=>[v.index,v.start_index,v.end_exclusive]),starts.map((v,i)=>[i,v,ends[i]]));
 eq("mapping.negative_rows",mp.negative_tail,w.chain.slice(138));
 for(let i=0;i<4;i++){
  eq("literal.accepted."+i,aa[i],w.aliasLinks[i].acceptedWord);
  eq("literal.incoming."+i,bb[i],w.aliasLinks[i].physicalInput);
  eq("literal.exact_center."+i,aa[i].center,bb[i].center);
  eq("literal.center_value."+i,aa[i].center,[0,12,null,null][i]);
  eq("mapping.input."+i,mp.segments[i].input,w.chain[starts[i]].input);
  eq("mapping.outputs."+i,mp.segments[i].outputs,w.chain.slice(starts[i],ends[i]).map(v=>v.output));
  eq("literal.endpoint."+i,tails[i].at(-1),aa[i]);
  for(let j=0;j<tails[i].length;j++)eq("literal.new_forward."+String(starts[i]+j),tails[i][j],w.chain[starts[i]+j].output);
  if(i>0)eq("literal.next_segment_input."+i,bb[i-1],w.chain[starts[i]].input);
 }
 for(let j=0;j<4;j++)eq("literal.new_negative."+String(138+j),negative[j],w.chain[138+j].output);
 eq("literal.negative_start",bb[3],w.chain[138].input);
 eq("literal.negative_terminal",negative.at(-1),{pairs:[4,6,4,7,7],center:null});
 eq("literal.saved_terminal",negative.at(-1),w.terminalWord);
 const sixAccepted=words(six.slice(six.indexOf("def acceptedWord"),six.indexOf("def incomingWord")));
 eq("reuse.single_boundary",mp.segments[0].input,sixAccepted[0]);
 eq("reuse.boundary_record",u.old_prefix_endpoint,sixAccepted[0]);
 eq("reuse.prefix_record",u.exact_prefix_edges,90);
 eq("reuse.root_alias",norm(section(s,"rootWord","acceptedWord")),"def rootWord : Word := Current398SixCollisionObstruction0001.rootWord");
 eq("reuse.root_literal",words(six.slice(six.indexOf("def rootWord"),six.indexOf("def acceptedWord"))),[w.rootWord]);
 const markers={
  "prefix_certificate":"(Current398SixCollisionObstruction0001.forward_segments_checked 0)",
  "prefix_layout":"(Current398SixCollisionObstruction0001.splice_layout_checked.2 0)",
  "negative_Core":"badChain_rejected M hc hs (incomingWord 3) negativeTail\n      negative_chain_checked",
  "first_cut_0":"else ⟨0, ha0, hb0⟩","first_cut_1":"else ⟨1, ha1, hb1⟩","first_cut_2":"else ⟨2, ha2, hb2⟩","terminal_cut_3":"⟨3, ha3, hnegative⟩",
  "propagate_1":"propagate 1 hb0","propagate_2":"propagate 2 hb1","propagate_3":"propagate 3 hb2",
  "empty_suffix":"(incomingWord i).pairs [] (acceptedWord i).center",
  "center_transfer":"simpa only [List.append_nil, splice_layout_checked.1 i] using hn"
 };
 for(const [k,v]of Object.entries(markers))ok("proof_shape."+k,s.includes(v));
 for(const name of ["root_word_requires_acceptance_cut","root_word_requires_state_separation"])ok("premises."+name,a.statements[name].includes("(hc : Closed M) (hs : Safe M) (hroot : M.accepts rootWord)"));
 ok("Core.forward_API",core.includes("(hcheck : checkForwardChain w ws = true) (ha : M.accepts w) :\n    ∀ v ∈ w :: ws, M.accepts v"));
 ok("Core.bad_API",core.includes("(hcheck : checkBadChain w ws = true) : ¬ M.accepts w"));
 ok("Core.suffix_API",core.includes("(p q s : List Nat) (c : Option Nat)")&&core.includes("(hq : ¬ M.accepts ⟨q ++ s, c⟩)"));
 ok("DFA.accepts_Bool",dfa.includes("def accepts {N : Nat} (M : DFA N) (w : Word) : Prop :=\n  M.final (M.run M.start w.pairs) w.center = true"));
 const instance="letI (w : Word) : Decidable (M.accepts w) :=\n    inferInstanceAs (Decidable\n      (M.final (M.run M.start w.pairs) w.center = true))";
 ok("constructive.instance_current",s.includes(instance));ok("constructive.instance_reused",x.FinalCut.raw.includes(instance));
 eq("new_certificate_proof_sites",(s.match(/decide \+kernel/g)||[]).length,3);
 eq("dependency.Root_FULL_status",f.status,"PASS_ROOT_CURRENT398_SIX_COLLISION_FULL_KERNEL_ACCEPTANCE");
 eq("dependency.Root_FULL_flag",f.full_kernel_acceptance,true);
 eq("dependency.source_SHA",f.source_sha256,x.six.pin.sha256);
 eq("dependency.Root_record",p.accepted_Six_FULL.git_blob,x.full.pin.git_blob);
 eq("dependency.complete_closure",p.accepted_Six_FULL.closure_modules,f.complete_closure);
 eq("dependency.accepted_count",Object.keys(f.complete_closure).length,16);
 eq("dependency.target_closure",p.total_closure,17);
 const fields={status:"PASS_LENGTH_FIVE398_FOUR_COLLISION_OBSTRUCTION_SOURCE_API",module:"P196.FoldedDFAMonitor.NativeRefinements.LengthFive398FourCollisionObstruction0001",namespace:"Agent104.DFASafety.NativeRefinements.LengthFive398FourCollisionObstruction0001",source_bytes:x.source.pin.bytes,source_sha256:x.source.pin.sha256,source_git_blob:x.source.pin.git_blob,source_status:"UNCOMPILED",direct_imports:direct,accepted_imports:Object.keys(f.complete_closure).length,total_closure:Object.keys(f.complete_closure).length+1,pending_FULL_imports:0,endpoint_count:names.length,ordered_endpoints:names.map(v=>q.namespace+"."+v),physical_witness_edges:w.chain.length,reused_certified_prefix_edges:r.exact_reused_Six_prefix_edges,new_forward_edges:tails.reduce((n,v)=>n+v.length,0),new_negative_edges:negative.length,segment_lengths:tails.map(v=>v.length),alias_boundaries:w.aliasLinks.map(v=>v.beforeImplication),exact_optional_centers_preserved:aa.every((v,i)=>v.center===bb[i].center),explicit_Closed_Safe_root_premises:true,seed_link_newly_proved:false,numeric_to_typed_correspondence:"OPEN",new_axioms:0,sorry_or_admit:0,physical_evaluations_by_author:0,old_finite_checks_replayed:0,compiler_calls:0,kernel_calls:0,original_requests:0,decoder_calls:0,archive_requests:0,activation_calls:0,target_kernel_acceptance:false,P196:"UNRESOLVED"};
 for(const [k,v]of Object.entries(q.required_review_fields))eq("typed."+k,fields[k],v);
 eq("typed.count",Object.keys(fields).length,35);
 const failed=checks.filter(v=>!v.pass).length;
 return {schema:"p196.independent.four_collision.source_checks.v1",status:failed?"FAIL":"PASS",passed:checks.length-failed,failed,checks,fields,retained_numeric_checks_adopted:889,retained_comparisons_replayed:0,source_execution:0,physical_predicate_evaluations:0,compiler_calls:0,kernel_calls:0};
};