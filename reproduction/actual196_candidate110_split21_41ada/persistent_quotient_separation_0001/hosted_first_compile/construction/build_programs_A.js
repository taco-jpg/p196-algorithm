return function buildGuardedProgramsA(s,I,H) {
"use strict";const c=I.config,D=I.donor,pin=H.pinText;
function put(p,r){s.raw[p]=r;s.files[p]={path:p,mode:"100644",...pin(r)};}
function work(path,fn){
 const old=D[path];if(typeof old!=="string")throw Error("Missing program "+path);
 if(s.program_derivations.some(x=>x.path===path))throw Error("Program already constructed "+path);
 let text=old;const operations=[];
 function swap(before,after,label,count){
  if(before===after)return;
  const offsets=[];let at=0;while((at=text.indexOf(before,at))>=0){offsets.push(at);at+=before.length;}
  if(count!==undefined&&offsets.length!==count)throw Error(path+" "+label+": expected "+count+", got "+offsets.length);
  if(!offsets.length)throw Error(path+" missing "+label);
  text=text.split(before).join(after);operations.push({label,before,after,count:offsets.length,before_offsets:offsets});
 }
 function maybe(a,b,label){if(text.includes(a))swap(a,b,label);}
 function rename(){
  maybe(c.template.prefix,c.new_prefix,"current package");
  maybe("reproduction/actual196_candidate110_split21_41ada/new_negative_probe_0001/bool_projection_repair_0001/source_preparation",c.target.source_prefix,"current source prefix");
  maybe("Agent104.DFASafety.NativeRefinements.NewNegativeConstraints0001",c.target.namespace,"qualified theorem namespace");
  maybe("NativeRefinements.NewNegativeConstraints0001","NativeRefinements.GuardedHornSeparation0001","theorem namespace suffix");
  maybe("Candidate110NewNegativeConstraints",c.target.short_name,"logical module basename");
  maybe("candidate110_new_negative22","guarded_horn_separation_0001","runtime and staging");
  maybe("candidate110-new-negative22","guarded-horn-separation-0001","protocol and workflow");
  maybe("CANDIDATE110_NEW_NEGATIVE_CONSTRAINTS_BOOL_PROJECTION_REPAIR_SOURCE_API","GUARDED_HORN_SEPARATION_0001_SOURCE_API","current source API status");
  maybe("CANDIDATE110_NEW_NEGATIVE_CONSTRAINTS","GUARDED_HORN_SEPARATION_0001","current operation statuses");
 }
 fn({swap,maybe,rename});
 let inverse=text;for(const o of [...operations].reverse())for(let k=o.before_offsets.length-1;k>=0;k--){const p=o.before_offsets[k]+k*(o.after.length-o.before.length);if(inverse.slice(p,p+o.after.length)!==o.after)throw Error("Inverse position "+path);inverse=inverse.slice(0,p)+o.before+inverse.slice(p+o.after.length);}
 if(inverse!==old)throw Error("Inverse body "+path);
 put(path,text);s.program_derivations.push({path,template_commit:c.template.commit,template_status:"INDEPENDENT_SOURCE_REVIEW_PUBLISHED",before:pin(old),after:pin(text),operations,operation_count:operations.length,substitution_count:operations.reduce((n,o)=>n+o.count,0),forward_exact:true,inverse_exact:true,source_evaluations:0});
}
const oldfile=p=>pin(D[p]);
work("compile_source/harness/compile_new_module.py",({swap,rename})=>{
 rename();swap(oldfile("compile_source/harness/execution_inputs.json").sha256,s.files["compile_source/harness/execution_inputs.json"].sha256,"current protection fixture",1);
 swap('ap.add_argument("--seconds",type=int,default=600)','ap.add_argument("--seconds",type=int,default=60)',"small-source strict budget",1);
});
work("restore_inputs.py",({swap,rename})=>{
 rename();swap(oldfile("requirements.json").sha256,s.files["requirements.json"].sha256,"current requirements and origin pin",2);
 swap(oldfile("checkout_payload_index.json").sha256,s.files["checkout_payload_index.json"].sha256,"current index pin",1);
 swap("CHECKOUT_INDEX_BYTES = "+oldfile("checkout_payload_index.json").bytes,"CHECKOUT_INDEX_BYTES = "+s.files["checkout_payload_index.json"].bytes,"current index size",1);
 const oi=JSON.parse(D["checkout_payload_index.json"]);
 swap(oi.git_tree,s.counts.checkout_tree,"current immutable payload tree",1);
 swap("== "+oi.total_payload_bytes,"== "+s.counts.checkout_bytes,"current payload total",1);
});
work("require_actual_dependencies.py",({swap,maybe,rename})=>{
 rename();swap("== 124099","== "+c.target.source.bytes,"current exact source byte count",2);
 swap("root_review['independent']['commit']","root_review['independent_review_commit']","actual Root independent commit selector",1);
 swap("root_review['independent']['record']['sha256']","root_review['independent_review_record']['sha256']","actual Root independent record selector",1);
 swap("root_review['compiler_calls'] == 0","root_review['actual_compile'] is None","actual Root uncompiled field",1);
 maybe("before seven-cell restoration","before GuardedHorn restoration","current docstring");
});
work("official/replay_owned_module.py",({swap})=>{
 swap("'timeout_per_step':180","'timeout_per_step':60","separate official timeout receipt",1);
 swap("timeout=180","timeout=60","separate official subprocess bound",1);
});
work("official/run_same_object.py",({swap,maybe,rename})=>{
 rename();swap(JSON.parse(D["plan.json"]).source_sha256,c.target.source.sha256,"current exact source digest",1);
 swap("SOURCE_BYTES = 124099","SOURCE_BYTES = "+c.target.source.bytes,"current exact source size",1);
 swap(oldfile("official/replay_owned_module.py").sha256,s.files["official/replay_owned_module.py"].sha256,"same-object helper digest",1);
 swap('["physical_edges_checked", "new_negative_words_rejected", "bounded_prefixes_nonbad"]','["accepted_input_requires_separation", "actual196_quotient_split_required"]',"two exact endpoint suffixes",2);
 swap("endpoint['endpoint_count'] == 3","endpoint['endpoint_count'] == 2","current endpoint plan count",1);
 swap("review['endpoint_count'] == 3","review['endpoint_count'] == 2","current operation peer endpoint count",1);
 swap("cr['timeout_seconds'] == 600","cr['timeout_seconds'] == 60","first strict receipt timeout",1);
 swap("'timeout_seconds': 180","'timeout_seconds': 60","official separate receipt timeout",1);
 swap("plan['official_timeout_per_step'] == 180","plan['official_timeout_per_step'] == 60","official plan timeout",1);
 swap("rec['timeout_per_step'] == 180","rec['timeout_per_step'] == 60","helper receipt timeout",1);
 swap("fresh_endpoint_audits=3","fresh_endpoint_audits=2","invocation keyword endpoint count",1);
 swap("'fresh_endpoint_audits': 3","'fresh_endpoint_audits': 2","final report endpoint count",1);
 maybe("three endpoints","two endpoints","endpoint caption");maybe("three endpoint statements","two endpoint statements","endpoint statement caption");
});
work("print_retained_diagnostics.py",({rename})=>rename());
work("owned_decoder/decode_owned_original.js",({rename})=>rename());
work("workflow.yml.draft",({rename})=>rename());
return s;
}