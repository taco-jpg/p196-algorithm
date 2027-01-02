return function(H,T,interfaceRaw,predecessorRendererRaw,predecessorInterfaceRaw,rawByPath,oldTemplateRaw,newTemplateRaw,oldRootRaw,oldManifestRaw,oldWorkflowRaw){
"use strict";
const INTERFACE_PIN={"bytes":19330,"sha256":"2da30912ea24e6e67abc6ee2976abad7b53aafb990691fca75b98e4120f53257","git_blob":"e9dbc37eab0343414155ecb8c38bb5126d47a636"};
function need(value,label){if(!value)throw Error("fresh21-run2-render: "+label);}
function object(value){return value!==null&&typeof value==="object"&&!Array.isArray(value);}
function canonical(value){if(Array.isArray(value))return value.map(canonical);if(object(value))return Object.fromEntries(Object.keys(value).sort().map(k=>[k,canonical(value[k])]));return value;}
function same(a,b){return JSON.stringify(canonical(a))===JSON.stringify(canonical(b));}
function encoded(value){return JSON.stringify(canonical(value),null,2)+"\n";}
function whole(raw,p,max,label){need(typeof raw==="string"&&p&&Number.isSafeInteger(p.bytes)&&p.bytes>=0&&p.bytes<=max&&same(H.pin(raw),p),label);}
function keys(value,expected){return object(value)&&same(Object.keys(value).sort(),expected.slice().sort());}
whole(interfaceRaw,INTERFACE_PIN,1048576,"complete successor interface");
const I=JSON.parse(interfaceRaw),P=I.module_prefix;
need(I.schema==="p196.fresh21.run2.render-interface.v1"&&I.repository==="taco-jpg/p196-algorithm","finite successor domain");
need(I.genuine_Root_input===null&&I.source_review===null&&I.changed_CI_files===3&&I.all_operations==="M"&&I.retained_static_files===17,"no embedded authority and exact3M");
need(I.required_run_number===2&&I.required_attempt===1&&I.original_Actions_requests===0&&I.remote_ref_writes===false,"one explicit bounded successor");
whole(predecessorRendererRaw,I.predecessor_renderer,1048576,"literal predecessor renderer");
whole(predecessorInterfaceRaw,I.predecessor_interface,1048576,"literal predecessor interface");
whole(oldTemplateRaw,I.predecessor_workflow_template,1048576,"literal predecessor workflow template");
whole(newTemplateRaw,I.workflow_template,1048576,"complete corrected workflow template");
const O=JSON.parse(predecessorInterfaceRaw);
need(P===".github/public-p196-later-eight-delta/"&&I.workflow_path===O.workflow_path&&same(I.static_files,O.static_files)&&same(I.selection,O.selection)&&same(I.target,O.target)&&same(I.physical_actual,O.physical_actual),"same literal source and seventeen static controls");
need(same(I.resource_policy,O.resource_policy)&&same(I.object_bounds,O.object_bounds),"all resource bounds literal");
const antecedent=new Function(predecessorRendererRaw)()(H,T,predecessorInterfaceRaw,rawByPath,oldTemplateRaw);
const oldInspection=antecedent.inspect();
need(oldInspection.static_files===17&&oldInspection.antecedent_cases===40&&oldInspection.current_cases===44&&oldInspection.fresh_modules===21,"literal predecessor scope");
const paths=[P+"root_binding.json",P+"control_manifest.json",I.workflow_path].sort();
need(keys(I.before_files,paths),"three exact existing destination beforeimages");
whole(oldRootRaw,I.before_files[P+"root_binding.json"],65536,"complete old genuine Root");
whole(oldManifestRaw,I.before_files[P+"control_manifest.json"],1048576,"complete old manifest");
whole(oldWorkflowRaw,I.before_files[I.workflow_path],1048576,"complete actual failed workflow");
const oldRoot=JSON.parse(oldRootRaw),oldManifest=JSON.parse(oldManifestRaw);
need(oldRoot.expected_run_number===1&&oldRoot.expected_attempt===1&&same(oldRoot.selection,I.selection)&&same(oldRoot.target,I.target),"closed first-run source binding");
const oldFiles={};for(const [path,identity] of Object.entries(I.static_files))oldFiles[path.slice(P.length)]=identity;
oldFiles["root_binding.json"]=H.pin(oldRootRaw);
need(same(oldManifest,{schema:"p196.public-later-eight-delta.controls.v1",files:oldFiles}),"all old manifest identities literal");
function substitute(template,root,rootPin,manifestPin){
 for(const tag of ["__CI_BRANCH__","__ROOT_SHA256__","__MANIFEST_SHA256__"])need(template.split(tag).length===2,"one caller placeholder "+tag);
 return template.replace("__CI_BRANCH__",root.expected_ci_ref.slice("refs/heads/".length)).replace("__ROOT_SHA256__",rootPin.sha256).replace("__MANIFEST_SHA256__",manifestPin.sha256);
}
need(substitute(oldTemplateRaw,oldRoot,H.pin(oldRootRaw),H.pin(oldManifestRaw))===oldWorkflowRaw,"actual prior caller full correspondence");
const selection=JSON.parse(rawByPath[P+"selection.json"]);
need(same(selection.physical_operations,I.physical_operations)&&selection.physical_operations.length===20,"literal twenty physical source additions");
const extra=selection.physical_operations.filter(r=>!r.path.startsWith("lean/")).map(r=>r.path);
need(same(extra,I.added_sparse_paths)&&extra.length===8&&extra.filter(p=>p.startsWith("docs/")).length===2&&extra.filter(p=>p.startsWith("research/")).length===6,"only exact two docs and six historical carriers");
const anchor="            /lean/\n",insertion=extra.map(p=>"            /"+p+"\n").join("");
need(oldTemplateRaw.split(anchor).length===2,"one immutable native sparse anchor");
const offset=oldTemplateRaw.indexOf(anchor)+anchor.length;
need(newTemplateRaw===oldTemplateRaw.slice(0,offset)+insertion+oldTemplateRaw.slice(offset),"one exact sparse insertion and complete inverse");
const driverPin=I.static_files[P+"canonical_delta_verify.py"];
need(newTemplateRaw.split(driverPin.sha256).length===2&&newTemplateRaw.includes("sha256sum --check --strict"),"unchanged exact whole driver checksum");
function inspect(){return {schema:"p196.fresh21.run2.static-inspection.v1",interface:INTERFACE_PIN,current_CI:I.current_CI,source:I.target,
 changed_CI_files:3,retained_static_files:17,physical_additions:20,native_additions:12,sparse_additions:extra,
 antecedent_cases:40,current_cases:44,fresh_native_modules:21,previous_failure:I.previous_failure,
 native_execution:false,genuine_Root_input:null,original_Actions_requests:0,remote_ref_writes:false};}
function validate(rootRaw,selectedRootPin,basisRaw,selectedBasisPin,reviewRaw){
 need(same(selectedBasisPin,I.current_CI.identity),"externally selected exact current CI basis");
 const admitted=antecedent.validate(rootRaw,selectedRootPin,basisRaw,selectedBasisPin,reviewRaw),root=admitted.root;
 need(root.ci_parent===I.current_CI.commit&&root.ci_tree===I.current_CI.tree&&root.ci_files===I.current_CI.files,"actual failed caller beforeimage");
 need(root.expected_run_number===2&&root.expected_attempt===1,"exact separately selected run2 attempt1");
 const mutable=new Set(I.root_fields_allowed_to_change);
 need(same([...mutable].sort(),["ci_files","ci_parent","ci_tree","expected_ci_parents","expected_run_number","source_review"]),"finite Root successor fields");
 need(keys(root,Object.keys(oldRoot)),"unchanged strict runtime Root schema");
 for(const key of Object.keys(root))if(!mutable.has(key))need(same(root[key],oldRoot[key]),"literal original Root field "+key);
 need(same(root.expected_ci_parents,[I.current_CI.commit,I.target.commit]),"literal runtime ordered-parent rule");
 for(const [path,identity] of Object.entries(I.static_files))need(same(admitted.basis.files[path],{mode:"100644",type:"blob",git_blob:identity.git_blob,bytes:identity.bytes}),"all17 actual controls retained "+path);
 for(const path of paths){const p=I.before_files[path];need(same(admitted.basis.files[path],{mode:"100644",type:"blob",git_blob:p.git_blob,bytes:p.bytes}),"exact selected existing caller beforeimage "+path);}
 return admitted;
}
function replaceCallerRows(rows,operations,invert=false){
 need(object(rows)&&Array.isArray(operations)&&typeof invert==="boolean","strict replacement arguments");
 need(paths.length===3&&operations.length===3&&same(operations.map(op=>op&&op.path),paths),"only three ordered caller replacements");
 const out={...rows};
 for(const op of (invert?operations.slice().reverse():operations)){
  need(keys(op,["kind","path","before","after"])&&op.kind==="M","only exact caller M");T.validatePath(op.path);
  for(const row of [op.before,op.after])need(keys(row,["mode","type","git_blob","bytes"])&&row.mode==="100644"&&row.type==="blob"&&/^[0-9a-f]{40}$/.test(row.git_blob)&&Number.isSafeInteger(row.bytes)&&row.bytes>=0,"complete typed caller image");
  need(!same(op.before,op.after),"distinct caller images");
  const before=invert?op.after:op.before,after=invert?op.before:op.after;
  need(Object.hasOwn(out,op.path)&&same(out[op.path],before),"exact replacement preimage "+op.path);
  out[op.path]=after;
 }
 need(Object.keys(out).length===Object.keys(rows).length,"replacement leaf count");
 return out;
}
function render(rootRaw,selectedRootPin,basisRaw,selectedBasisPin,reviewRaw){
 const a=validate(rootRaw,selectedRootPin,basisRaw,selectedBasisPin,reviewRaw),root=a.root;
 const files={};const manifestFiles={};for(const [path,identity] of Object.entries(I.static_files))manifestFiles[path.slice(P.length)]=identity;
 manifestFiles["root_binding.json"]=selectedRootPin;
 files[P+"root_binding.json"]=rootRaw;
 files[P+"control_manifest.json"]=encoded({schema:"p196.public-later-eight-delta.controls.v1",files:manifestFiles});
 const manifestPin=H.pin(files[P+"control_manifest.json"]);
 files[I.workflow_path]=substitute(newTemplateRaw,root,selectedRootPin,manifestPin);
 need(files[I.workflow_path].split(driverPin.sha256).length===2&&files[I.workflow_path].split(selectedRootPin.sha256).length===2&&files[I.workflow_path].split(manifestPin.sha256).length===2,"exact unchanged driver and new binding checksums");
 const operations=paths.map(path=>{const p=H.pin(files[path]);need(p.git_blob!==a.basis.files[path].git_blob,"all three actual replacements differ");return {kind:"M",path,before:a.basis.files[path],after:{mode:"100644",type:"blob",git_blob:p.git_blob,bytes:p.bytes}};});
 const after=replaceCallerRows(a.basis.files,operations),built=T.build(after),inverse=replaceCallerRows(after,operations,true);
 need(built.files===root.ci_files&&Object.keys(inverse).length===root.ci_files,"unchanged complete leaf count");
 const changed=new Set(paths);
 for(const [path,row] of Object.entries(a.basis.files)){need(same(inverse[path],row),"complete native inverse "+path);if(!changed.has(path))need(same(after[path],row),"literal unmodified prior leaf "+path);}
 const dirs=new Set([""]);for(const path of paths){let dir=T.split(path)[0];while(dir){dirs.add(dir);dir=T.split(dir)[0];}}
 const ordered=[...dirs].sort((x,y)=>y.split("/").length-x.split("/").length||y.length-x.length||x.localeCompare(y));
 const frames=ordered.map(path=>({path,before:a.built.providers[path],after:built.providers[path]}));
 need(frames.every(f=>f.before&&f.after&&f.before.truncated===false&&f.after.truncated===false),"whole existing changed native directories");
 return encoded({schema:"p196.fresh21.run2.rendered-source.v1",interface:INTERFACE_PIN,selected_Root_input:selectedRootPin,
 selected_CI_basis:selectedBasisPin,independent_source_review:root.source_review,previous_failure:I.previous_failure,
 before:{commit:root.ci_parent,tree:root.ci_tree,files:root.ci_files},after:{tree:built.ids[""],files:built.files,parents:root.expected_ci_parents},
 source_target:I.target,operations,full_afterimages:files,
 full_beforeimages:{[P+"root_binding.json"]:oldRootRaw,[P+"control_manifest.json"]:oldManifestRaw,[I.workflow_path]:oldWorkflowRaw},
 inverse_operations:operations.slice().reverse().map(r=>({kind:"M",path:r.path,before:r.after,after:r.before})),native_frames:frames,
 modified_paths:3,retained_static_controls:17,literal_prior_leaf_count:root.ci_files-3,all_other_leaves_literal:true,full_inverse_verified:true,
 sparse_paths_added:extra,antecedent_cases:40,current_cases:44,fresh_native_modules:21,source_preparation_only:true,
 inherited_native_credit:0,native_execution:false,original_Actions_endpoint_requests:0,remote_ref_writes:false,whole_repository_native_acceptance:null});
}
return {inspect,validate,render};
};
