function staticPartitionReview(D){
const checks=[]; const norm=x=>Array.isArray(x)?x.map(norm):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,norm(x[k])])):x; const eq=(id,a,b)=>checks.push({id,pass:JSON.stringify(norm(a))===JSON.stringify(norm(b)),actual:a,expected:b});const yes=(id,x)=>eq(id,!!x,true);
const S=D.segments,C=D.current,O=D.old,R=D.request,G=D.change;
eq("current_pin",D.currentPin,R.source);eq("old_pin",D.oldPin,R.old_source);
eq("prefix_utf16",S.prefix_utf16,1440960);eq("prefix_utf8",S.prefix_utf8,1440968);
eq("derivation_prefix_utf16",G.source_prefix_utf16_offset,S.prefix_utf16);eq("derivation_prefix_utf8",G.preserved_prefix_utf8_bytes,S.prefix_utf8);
yes("suffix_claim_is_covered",S.suffix_utf8>=G.preserved_suffix_utf8_bytes);
eq("declared_suffix_exact",C.slice(-G.preserved_suffix_utf8_bytes),O.slice(-G.preserved_suffix_utf8_bytes));
eq("certificate_public_statement",S.statement,S.old_statement);eq("certificate_declared_statement",G.old_certificate_statement,S.statement);
eq("induction_and_suffix",S.new_suffix,S.old_suffix);
eq("existing_public_names",S.public_names_new,S.public_names_old);eq("existing_definition_order",S.definitions_new.slice(0,-1),S.definitions_old);
eq("old_definition_count",S.definitions_old.length,14);eq("one_new_helper",S.definitions_new.at(-1),"transitionMaskRow");
eq("public_endpoints",S.public_names_new,["transition_mask_certificate","quotient_language_eq"]);
eq("imports",C.match(/^import .*$/gm),["import P196.FoldedDFAMonitor.FinitePrefixCertificate.Core"]);
eq("options_unchanged",C.match(/^set_option .*$/gm),O.match(/^set_option .*$/gm));
eq("axiom_prints_unchanged",C.match(/^#print axioms .*$/gm),O.match(/^#print axioms .*$/gm));
eq("state_defs",C.match(/^def (?:originalStates|quotientStates) : Nat := \d+$/gm),["def originalStates : Nat := 7877","def quotientStates : Nat := 5817"]);
const expectedRow="private def transitionMaskRow (s : Nat) : Prop :=\n  mapState s < quotientStates ∧\n  originalOutput s = quotientOutput (mapState s) ∧\n  ∀ a : Fin 19,\n    originalStep s a < originalStates ∧\n    mapState (originalStep s a) = quotientStep (mapState s) a";
eq("private_row_exact",C.slice(C.indexOf("private def transitionMaskRow"),C.indexOf("\nprivate theorem transition_mask_block_0000")).trimEnd(),expectedRow);
const blocks=[...C.matchAll(/^private theorem (transition_mask_block_\d{4}) :\n    ∀ i : Fin (\d+), transitionMaskRow \((\d+) \+ i.val\) := by\n  decide \+kernel\n#check \1$/gm)].map(x=>({name:x[1],size:+x[2],lo:+x[3],hi:+x[3]+ +x[2]}));
eq("blocks.count",blocks.length,31);eq("blocks.declarations",(C.match(/^private theorem transition_mask_block_/gm)||[]).length,31);
eq("blocks.decisions",(S.preamble_and_blocks.match(/^  decide \+kernel$/gm)||[]).length,31);
eq("markers.ordered",C.match(/^#check .*$/gm),["#check quotientRun",...blocks.map(b=>"#check "+b.name)]);
let cursor=0;
for(let i=0;i<blocks.length;i++){const b=blocks[i];eq("block."+i+".name",b.name,"transition_mask_block_"+String(i).padStart(4,"0"));eq("block."+i+".lo",b.lo,256*i);eq("block."+i+".size",b.size,i===30?197:256);eq("block."+i+".adjacent",b.lo,cursor);eq("block."+i+".derivation",G.chunk_ranges[i],{index:i,...b});cursor=b.hi;}
eq("blocks.coverage",cursor,7877);eq("blocks.claimed_coverage",G.covered_state_count,7877);
const ts=S.assembly.split("\n").filter(x=>x.trim()).map((line,i)=>{const m=line.match(/^(\s*)(?:([·]) )?(.*)$/);return {i,indent:m[1].length+(m[2]?2:0),bullet:!!m[2],text:m[3]};});
eq("assembly.prologue",ts.slice(0,3).map(x=>x.text),["intro s","change transitionMaskRow s.val","have hs : s.val < 7877 := s.isLt"]);
const nodes=[],leaves=[],names=new Set();
function parse(i,ind,lo,hi,depth){const t=ts[i];if(!t)throw Error("missing node "+i);eq("node."+i+".indent",t.indent,ind);
let m=t.text.match(/^by_cases (hcut\d+) : s.val < (\d+)$/);
if(m){const cut=+m[2];yes("cut."+m[1]+".internal",lo<cut&&cut<hi);yes("cut."+m[1]+".unique",!names.has(m[1]));names.add(m[1]);nodes.push({name:m[1],lo,hi,cut,depth});return parse(parse(i+1,ind+2,lo,cut,depth+1),ind+2,cut,hi,depth+1);}
m=t.text.match(/^have hi : s.val - (\d+) < (\d+) := by omega$/);if(!m)throw Error("unexpected assembly "+t.text);
const off=+m[1],sz=+m[2],n=leaves.length,b=blocks[n];
eq("leaf."+n+".lo",off,lo);eq("leaf."+n+".hi",off+sz,hi);eq("leaf."+n+".blocklo",off,b.lo);eq("leaf."+n+".blocksize",sz,b.size);
eq("leaf."+n+".equality",ts[i+1]?.text,"have heq : "+off+" + (s.val - "+off+") = s.val := by omega");
eq("leaf."+n+".application",ts[i+2]?.text,"simpa only [heq] using ("+b.name+" ⟨s.val - "+off+", hi⟩)");
eq("leaf."+n+".continuation_indents",[ts[i+1]?.indent,ts[i+2]?.indent],[ind,ind]);
eq("leaf."+n+".bullets",[t.bullet,ts[i+1]?.bullet,ts[i+2]?.bullet],[true,false,false]);
leaves.push({name:b.name,lo,hi,sz,depth,source_line:i});return i+3;}
const end=parse(3,2,0,7877,0);
eq("assembly.complete",end,ts.length);eq("assembly.branches",nodes.length,30);eq("assembly.leaves",leaves.length,31);
eq("assembly.maxdepth",Math.max(...leaves.map(x=>x.depth)),5);eq("assembly.mindepth",Math.min(...leaves.map(x=>x.depth)),4);
eq("assembly.omega_count",(S.assembly.match(/:= by omega/g)||[]).length,62);
for(const [k,v]of Object.entries({words:"List (Fin 19)",original_states:7877,quotient_states:5817,minimality:false,physical_graph_correspondence:false,seed_reachability:false,closed_safe_monitor:false}))eq("scope."+k,R.retained_scope[k],v);
for(const [k,v]of Object.entries({accepted_imports:13,total_closure:14,endpoint_count:2,subject_calls:0,compiler_calls:0,kernel_calls:0,finite_evaluations:0,original_requests:0,decoder_calls:0,activation_calls:0,Root_owns_activation:true,compiled:false,P196:"UNRESOLVED"}))eq("request."+k,R[k],v);
eq("request.parent",R.parent,D.subject.parent);eq("request.endpoints",R.endpoints,D.oldRoot.ordered_endpoints);
eq("request.Root_api",R.old_Root_source_API.rows[0].sha256,D.oldRootPin.sha256);
eq("Core.pin",D.corePin,{bytes:8142,sha256:"b0f93556db2b4dbf8674b9c9789b5052a537dc00f726cfe89db0f64a29148150",git_blob:"e2f8778a589af0f6ff302d2490cbb5a00c8d3ade"});
yes("Core.omega_source_precedent",/^\s+omega$/m.test(D.core));yes("Core.simpa_source_precedent",/simpa only \[/.test(D.core));
for(const [name,re]of [["sorry",/\bsorry\b/],["admit",/\badmit\b/],["axiom_declaration",/^\s*(?:private\s+)?axiom\s/m],["native_decide",/\bnative_decide\b/],["decide_native",/\bdecide\s+\+native\b/]])eq("no_"+name,re.test(C),false);
for(const [k,v]of Object.entries({compile_seconds:600,same_object_kernel_seconds:600,fresh_imported_axiom_seconds:60,address_space_bytes:8589934592,threads:1,stack_kib:262144,warnings_fatal:true,old_accepted_proof_replays:0,target_new_compiles_maximum:1,stage_progress_markers:32,old_attempt_closed:true,performance_measured:false}))eq("budget."+k,D.budget[k],v);
eq("budget.source",D.budget.source,R.source);eq("failure.candidate",D.failure.actual.source_commit,D.audit.subject.source_commit);eq("failure.custody",D.failure.complete_custody,D.audit.custody.commit);
eq("failure.status",D.failure.compiler_status,D.audit.actual_compiler.status);eq("failure.empty_log",D.failure.compiler_log.bytes,D.audit.actual_compiler.compiler_log_bytes);
eq("failure.unlocalized",D.failure.source_prefix_completed_at_timeout,"NOT_OBSERVED_FROM_EMPTY_LOG");eq("failure.official0",D.failure.official_helper_calls,0);
return {schema:"p196.independent.third_preimage.partition_source_static_checks.v1",status:checks.every(x=>x.pass)?"PASS_STRUCTURAL_WITH_SEPARATE_DECIDABILITY_BLOCKER":"FINDINGS",checks,total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,blocks,nodes,leaves,finite_predicates_evaluated:0,compiler_calls:0,subject_calls:0};
}
