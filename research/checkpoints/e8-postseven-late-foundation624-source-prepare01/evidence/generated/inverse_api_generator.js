(function(F,C,N,D,W,Refs,G,H){
const eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
function lines(t){return t.match(/[^\n]*\n|[^\n]+$/g)||[];}
function diff(before,after){
 const a=lines(before),b=lines(after),an=a.length,bn=b.length;
 const dp=Array.from({length:an+1},()=>new Uint16Array(bn+1));
 for(let i=an-1;i>=0;i--)for(let j=bn-1;j>=0;j--)dp[i][j]=a[i]===b[j]?dp[i+1][j+1]+1:Math.max(dp[i+1][j],dp[i][j+1]);
 let i=0,j=0,ai=0,bj=0,cur=null;const out=[];
 function end(){if(cur){cur.old_end_utf16=ai;cur.new_end_utf16=bj;out.push(cur);cur=null;}}
 while(i<an||j<bn){
  if(i<an&&j<bn&&a[i]===b[j]){end();ai+=a[i++].length;bj+=b[j++].length;continue;}
  if(!cur)cur={old_start_utf16:ai,new_start_utf16:bj,old_text:"",new_text:""};
  if(j>=bn||(i<an&&dp[i+1][j]>=dp[i][j+1])){cur.old_text+=a[i];ai+=a[i++].length;}
  else{cur.new_text+=b[j];bj+=b[j++].length;}
 }end();
 let f=before,r=after;for(const x of [...out].reverse()){f=f.slice(0,x.old_start_utf16)+x.new_text+f.slice(x.old_end_utf16);r=r.slice(0,x.new_start_utf16)+x.old_text+r.slice(x.new_end_utf16);}
 if(f!==after||r!==before)throw Error("inverse");
 return{before:G.textPin(before),after:G.textPin(after),groups:out,forward_exact:true,reverse_exact:true};
}
function jsondiff(oldFile,newFile){
 const a=oldFile.value,b=newFile.value;const changes=[...new Set([...Object.keys(a),...Object.keys(b)])].filter(k=>!eq(a[k],b[k])).map(k=>({key:k,before_exists:Object.hasOwn(a,k),after_exists:Object.hasOwn(b,k),...(Object.hasOwn(a,k)?{before:a[k]}:{}),...(Object.hasOwn(b,k)?{after:b[k]}:{})}));
 function apply(v,direction){const o={...v};for(const c of changes){const has=c[direction+"_exists"];if(has)o[c.key]=c[direction];else delete o[c.key];}const ord=direction==="after"?Object.keys(b):Object.keys(a);return JSON.stringify(Object.fromEntries(ord.map(k=>[k,o[k]])),null,2)+"\n";}
 if(apply(a,"after")!==newFile.text||apply(b,"before")!==oldFile.text)throw Error("JSON text inverse");
 return{before:oldFile.pin,after:newFile.pin,before_key_order:Object.keys(a),after_key_order:Object.keys(b),changes,forward_exact:true,reverse_exact:true};
}
function declarations(text){
 const starts=[...text.matchAll(/^(?:async )?def ([A-Za-z_]\w*)\s*\(/gm)].map(m=>({name:m[1],start_utf16:m.index}));
 return starts.map((row,i)=>{
 let depth=0,quote=null,triple=false,escape=false,endHeader=-1;
 for(let p=row.start_utf16;p<text.length;p++){
 const ch=text[p];if(quote){if(escape){escape=false;continue;}if(ch==="\\"){escape=true;continue;}if(triple){if(text.slice(p,p+3)===quote.repeat(3)){p+=2;quote=null;triple=false;}}else if(ch===quote)quote=null;continue;}
 if(ch==='"'||ch==="'"){quote=ch;triple=text.slice(p,p+3)===ch.repeat(3);if(triple)p+=2;continue;}
 if("([{".includes(ch))depth++;else if(")]}".includes(ch))depth--;else if(ch===":"&&depth===0){endHeader=p+1;break;}
 }
 if(endHeader<0)throw Error("no header "+row.name);
 let end=i+1<starts.length?starts[i+1].start_utf16:text.indexOf('\nif __name__',row.start_utf16);
 if(end<0)end=text.length;
 const body=text.slice(row.start_utf16,end).trimEnd(),header=text.slice(row.start_utf16,endHeader);
 return {...row,header_end_utf16:endHeader,end_utf16:row.start_utf16+body.length,header,definition:body,header_pin:G.textPin(header),definition_pin:G.textPin(body)};
 });
}
const inverse={schema:"e8-postseven-late-foundation624-source-preparer-exact-inverses-v1",
 executed_baseline:{head:"8d179bdb1a6bafc63f926a0f25d8b027e798a494",run:52177884080,job:161348171619,packet:F.oldpacket.pin,terminal:F.prefixprepareterminal.pin},
 driver:{before:F.olddriver.pin,after:D.driver.pin,groups:D.driverEdits.map(e=>({role:e.role,old_start_utf16:e.start,old_end_utf16:e.end,new_start_utf16:e.new_start,new_end_utf16:e.new_end,old_text:e.before,new_text:e.after})),forward_exact:true,reverse_exact:true},
 workflow:diff(F.oldworkflow.text,W.workflow.text),assembler:diff(F.partshelper.text,D.assembler.text),
 json:{outer:jsondiff(F.oldouter,W.outer),static:jsondiff(F.oldstatic,N.staticfile),proof_plan:jsondiff(F.oldproofplan,N.proofplan),target_descriptor:jsondiff(F.olddescriptor,N.descriptor)},
 existing_restore:{historical:F.restorehelper.pin,current:F.foundationrestore.pin,literal_inverse:diff(F.restorehelper.text,F.foundationrestore.text),new_current_bytes:false},
 existing_validator:{historical:F.c458.pin,current:F.df79.pin,new_current_bytes:false},
 source_bytes_changed:0,compiler_or_proof_limits_changed:0};
const files=[
 ["current_driver",D.driver],["executed_driver",F.olddriver],["current_parts",D.assembler],["executed_parts",F.partshelper],
 ["unchanged_restore6c",F.foundationrestore],["unchanged_df79",F.df79],
 ...Object.entries(Refs).filter(([id])=>["e7b8a1e26ffc9717224c3e449a8898d731dc0667","5ed8f93d8c0294faf15352feed0b8772de3fa598"].includes(id)).map(([id,r])=>["unchanged_base_"+id.slice(0,8),r])
];
const funcs=files.map(([role,file])=>({role,source:file.pin,declarations:declarations(file.text)}));
const current=funcs[0].declarations,old=funcs[1].declarations;
const comparisons=current.map((d,i)=>({name:d.name,header_unchanged:d.header===old[i].header,body_unchanged:d.definition===old[i].definition,current:d.definition_pin,executed:old[i].definition_pin}));
const api={schema:"e8-postseven-late-foundation624-source-preparer-control-api-v1",
 status:"AUTHOR_SOURCE_CONTROL_INTERFACE_UNCOMPILED_AND_UNEXECUTED",
 source_admission:F.admission.pin,source_pair_review:F.pairgenuine.pin,source_API:F.pairAPI.pin,
 fixed_parent:C.parent,fixed_tree:C.parent_tree,executed_baseline:inverse.executed_baseline,
 ordered_sources:N.descriptor.value.targets.map(r=>({module:r.module,...Object.fromEntries(["git_blob","sha256","bytes","imports","endpoints","options","intended_types"].map(k=>[k,r[k]]))})),
 exact_input:N.accepted,accepted_dependencies:F.required.pin,source_control_installations:N.sourceControls,
 full_function_sources:funcs,driver_function_comparison:comparisons,
 driver_function_count:current.length,unchanged_driver_functions:comparisons.filter(x=>x.body_unchanged).length,
 wrapper_plan:W.outer.pin,workflow:W.workflow.pin,static_inputs:N.staticfile.pin,target_descriptor:N.descriptor.pin,
 scopes:{targets:2,endpoints:4,endpoint_counts:[2,2],accepted_records:102,old_records:100,accepted_Crop:1,accepted_Foundation:1,
 pending_external_providers:0,pending_same_cohort_edges:N.stage.same_cohort_imports,bundle_files:N.bundle.length,data_writes:N.stage.fresh_data_write_count,controls:7,total_writes:N.stage.fresh_write_count,
 evidence:N.proofplan.value.evidence.length,support:N.proofplan.value.support_files.length,checkout_paths:W.paths.length},
 gates:{strict_source_tokens:true,options_unchanged:true,exact_types:true,exact_private_suppliers:true,exact_declared_ancestors:true,accepted_objects_input_only:true,accepted_rebuild:false,accepted_replay:false,
 source_maintenance_only:true,original_104_maintenance_reused:true,source_control_signatures_unchanged:true},
 null_future:{source_commit:null,source_tree:null,source_freeze:null,source_bundle:null,source_plan:null,native_result:null},
 imported_type_audit_qualification:"Future native gate imports #print axioms; intended theorem types are separately bound by exact source/API and strict compilation, not by an asserted imported #check action.",
 actions:{compiler:0,kernel_replay:0,original:0,opaque_body:0,local_source_get:0,refs:0},
 historical_qualifications:["The pair author/API keeps its earlier actual_successor=null as history; this controller binds later admission2dbfb2e4 explicitly.",
 "The restore helper6c and validator df79 are existing exact deployed helper bodies; no new validator algorithm is authored.",
 "The command label restore_crop623 remains the inherited diagnostic filename; its exact operative input is Foundation624.",
 "The frozen existing source-bundle commit8e23 is LOCAL to its bound bundle and is never inferred to exist remotely."]};
return{inverse,api};
})