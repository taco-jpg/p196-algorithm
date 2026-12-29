return function(H,I){
const checks=[],ck=(check,pass)=>{checks.push({check,pass:!!pass});if(!pass)throw Object.assign(Error(check),{checks});};
const eq=(a,b)=>a===null||b===null?a===b:["mode","bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
const copy=x=>x===null?null:{mode:x.mode,bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob};
const initial=new Map(),state=new Map(),transitions=[],counts={logical:0,additions:0,modifications:0,deletions:0,renames:0};let implicit=0;
const init=(p,x)=>{if(!state.has(p)){initial.set(p,copy(x));state.set(p,copy(x));}};
for(const group of I.groups){
 ck(group.name+" one component",group.value.components.length===1);
 for(const[i,e]of group.value.components[0].entries.entries()){
  const q=group.name+"/"+i;counts.logical++;
  ck(q+" explicit source transform",Array.isArray(e.source_to_current));
  if(e.origin&&e.origin.identity.git_blob!==e.after.git_blob&&e.source_to_current==null)implicit++;
  if(e.rename_from){
   init(e.rename_from,e.before);init(e.path,null);
   ck(q+" exact old rename tuple",eq(state.get(e.rename_from),e.before));ck(q+" absent destination",state.get(e.path)===null);ck(q+" literal body and mode",eq(e.before,e.after));
   state.set(e.rename_from,null);state.set(e.path,copy(e.after));counts.additions++;counts.deletions++;counts.renames++;
   transitions.push({group:group.name,row:i,kind:"rename",from:e.rename_from,path:e.path,before:copy(e.before),after:copy(e.after)});
  }else{
   init(e.path,e.before);ck(q+" exact chronological preimage",eq(state.get(e.path),e.before));
   ck(q+" complete after tuple",!!e.after&&["100644","100755"].includes(e.after.mode)&&/^[0-9a-f]{40}$/.test(e.after.git_blob)&&/^[0-9a-f]{64}$/.test(e.after.sha256)&&Number.isSafeInteger(e.after.bytes)&&e.after.bytes>=0);
   state.set(e.path,copy(e.after));if(e.before===null)counts.additions++;else counts.modifications++;
   transitions.push({group:group.name,row:i,kind:e.before===null?"add":"modify",path:e.path,before:copy(e.before),after:copy(e.after)});
  }
 }
}
const proofs=new Map(I.sourceCut.value.complete_selected_path_proofs.map(x=>[x.path,x])),paths=[...state.keys()].sort();
ck("691 exact affected source-cut paths",paths.length===691&&proofs.size===691&&paths.every(p=>proofs.has(p)));
const classify=(p,x)=>{const o=proofs.get(p).entry;if(o===null)return x===null?"absent":"added";if(x===null)return"deleted";return x.git_blob===o.sha&&x.mode===o.mode&&x.bytes===o.size?"unchanged":"modified";};
const summarize=m=>{const c={added:0,deleted:0,modified:0,unchanged:0,absent:0,present:0};for(const p of paths){const v=m.get(p);c[classify(p,v)]++;if(v!==null)c.present++;}return c;};
const before=summarize(initial),after=summarize(state),P=I.previousCounts;
ck("exact 694 logical and 695 physical transitions",counts.logical===694&&counts.additions===681&&counts.modifications===13&&counts.deletions===1&&counts.renames===1);
ck("initial affected paths",before.present===10&&before.added===5&&before.modified===1&&before.unchanged===4&&before.deleted===0);
ck("final affected paths",after.present===690&&after.added===686&&after.modified===4&&after.deleted===1&&after.unchanged===0);
ck("accepted C38 count tuple",JSON.stringify(P)===JSON.stringify({original_source_cut_files:18886,change_records:18891,distinct_changed_paths:18851,additions:18527,replacement_operations:364,net_modified_paths:324,candidate_files:37413}));
const da=after.added-before.added,dm=after.modified-before.modified,dd=after.deleted-before.deleted;
const current={...P,change_records:P.change_records+counts.logical,distinct_changed_paths:P.distinct_changed_paths+da+dm+dd,additions:P.additions+da,replacement_operations:P.replacement_operations+counts.modifications,net_modified_paths:P.net_modified_paths+dm,candidate_files:P.candidate_files+counts.additions-counts.deletions,retired_source_cut_paths:dd,rename_operations:counts.renames,physical_leaf_operations:P.change_records+counts.additions+counts.modifications+counts.deletions};
ck("tracked-file algebra includes retired path",current.candidate_files===current.original_source_cut_files+current.additions-current.retired_source_cut_paths);
ck("changed-path algebra includes retired path",current.distinct_changed_paths===current.additions+current.net_modified_paths+current.retired_source_cut_paths);
ck("logical-record algebra counts rename once",current.change_records===current.additions+current.replacement_operations);
ck("exact derived tuple",current.change_records===19585&&current.distinct_changed_paths===19536&&current.additions===19208&&current.replacement_operations===377&&current.net_modified_paths===327&&current.candidate_files===38093&&current.physical_leaf_operations===19586);
ck("zero new implicit origin tuples",implicit===0);
return{proof:{schema:"p196.accounting.C39-C42.incremental-count-proof.v1",author:"/root/union_lean_inputs",status:"EXACT_STATIC_TRANSITIONS_PHYSICAL_CANDIDATE_BINDING_SEPARATE",accepted_previous_plan:I.previousPlan,source_cut_proof:I.sourceCut.identity,components:I.groups.map(g=>({name:g.name,identity:g.identity,entries:g.value.components[0].entries.length})),before:P,local_before:before,local_after:after,transition_counts:counts,delta:{net_added_paths:da,net_modified_paths:dm,retired_source_cut_paths:dd,tracked_files:counts.additions-counts.deletions,distinct_changed_paths:da+dm+dd},after:current,complete_ordered_transition_observations:transitions,complete_affected_paths:paths.map(path=>({path,source_cut:proofs.get(path).entry,before:initial.get(path),after:state.get(path),before_class:classify(path,initial.get(path)),after_class:classify(path,state.get(path))})),definitions:{change_records:"Logical worker records; the exact generator rename is one record.",physical_leaf_operations:"Chronological Git leaf operations; the rename is an addition and a deletion.",additions:"Final paths absent from SOURCE_CUT, including the renamed destination.",retired_source_cut_paths:"SOURCE_CUT paths absent at this stage.",distinct_changed_paths:"Final source-cut differences including additions, modifications and retired paths.",candidate_files:"Derived tracked-file count, not a fresh runtime census."},new_implicit_fallback_tuples:0,final_native31:null,final_documentation32:null,actual_final_census:null,final_runtime:null,qualification:"Only the four exact source-selected transitions are composed. Genuine Main27 and reader commits are separately bound after Root materialization. This is not a new complete payload census, Python execution, native acceptance or final INPUT."},checks,check_count:checks.length,all_pass:checks.every(x=>x.pass)};
};