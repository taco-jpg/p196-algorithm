function checkCausalContinuationTyped(prepared,catalogText,providerText,render,identityOf,fixtureMaker,baseNegatives){
 const cp=x=>JSON.parse(JSON.stringify(x)),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const demand=(b,label)=>{if(!b)throw Error(label);},fixture=fixtureMaker(prepared,catalogText,providerText,identityOf,render),out=render(fixture,identityOf);
 const begin="<!-- FFBA_ROOT_CAUSAL12_LEDGER_REPAIR01_FIRST_ENTRY_ADMISSIONS_V1 -->",end="<!-- /FFBA_ROOT_CAUSAL12_LEDGER_REPAIR01_FIRST_ENTRY_ADMISSIONS_V1 -->";
 demand(same(out.files.map(x=>Object.keys(x.binding).length),[31,36,36,36]),"Exact current binding shapes");
 demand(Object.keys(out.admission).length===8&&out.admission.schema==="FFBA_ROOT_ACTUAL17_FIRST_ENTRY_ADMISSIONS_V1","Exact eight-field admission");
 demand(out.raw_admission===begin+"\n"+JSON.stringify(out.admission,null,2)+"\n"+end,"Exact cohort-specific raw admission");
 for(let i=0;i<4;i++){
  const f=out.files[i],expected=(i===0?prepared.global_source_entry_prefix:prepared.global_continuation_entry_prefix)+"/"+fixture.catalog.sources[i].source_identity.git_blob+".json";
  demand(f.path===expected&&f.binding.global_entry_path===expected,"Exact current path "+i);
  demand(same(identityOf(f.content_utf8),f.content_identity)&&same(JSON.parse(f.content_utf8),f.binding),"Exact binding bytes "+i);
  if(i>0)demand(same(f.binding.direct_project_dependency_plan,prepared.zero_entry_continuation_policy.source_contracts[i-1].current_dependency_plan),"Exact held current dependency "+i);
 }
 const results=[],set=(obj,path,value)=>{let p=obj;for(const k of path.slice(0,-1))p=p[k];p[path[path.length-1]]=value;};
 function reject(label,d){let error=null;try{render(d,identityOf);}catch(e){error=String(e.message||e);}demand(error!==null,"Accepted negative "+label);results.push({label,rejected:true,error});}
 function refresh(d){d.manifest_utf8=JSON.stringify(d.manifest,null,2)+"\n";d.manifest_identity=identityOf(d.manifest_utf8);}
 demand(baseNegatives.length===62,"Exact inherited 62-fixture inventory");
 for(const n of baseNegatives){const d=cp(fixture);let value=cp(n.value);if(value&&typeof value==="object"&&Object.prototype.hasOwnProperty.call(value,"suffix_added"))value=d[value.base_field]+value.suffix_added;else if(value&&typeof value==="object"&&Object.prototype.hasOwnProperty.call(value,"truncate_to"))value=d.original_successes.slice(0,value.truncate_to);set(d,n.path,value);if(n.path[0]==="manifest")refresh(d);reject(n.label,d);}
 const policyMutants=[
  ["recursive continuation",["recursive_continuation"],true],
  ["old run retry",["old_run_retry"],true],
  ["old global overwrite",["old_global_file_overwrites"],1],
  ["two compiler entries",["maximum_total_compiler_entries_per_source"],2],
  ["two continuation claims",["maximum_continuation_claims_per_source"],2],
  ["wrong continued set",["continued_target_indices"],[3,4]],
  ["wrong fresh set",["fresh_target_indices"],[1,2]],
  ["wrong current copy count",["current_context_count"],17]
 ];
 for(let j=0;j<3;j++)policyMutants.push(
  ["held"+(j+2)+" already entered",["source_contracts",j,"original_native_entries"],1],
  ["held"+(j+2)+" wrong old index",["source_contracts",j,"original_target_index"],1],
  ["held"+(j+2)+" wrong current index",["source_contracts",j,"current_target_index"],1],
  ["held"+(j+2)+" original binding bytes",["source_contracts",j,"original_binding_full_utf8"],prepared.zero_entry_continuation_policy.source_contracts[j].original_binding_full_utf8+" "],
  ["held"+(j+2)+" overwrite original path",["source_contracts",j,"proposed_once_only_continuation_path"],prepared.zero_entry_continuation_policy.source_contracts[j].original_global_path]
 );
 for(const [label,path,value]of policyMutants){const d=cp(fixture);for(const m of [d.prepared_manifest,d.manifest]){set(m.zero_entry_continuation_policy,path,cp(value));m.unentered_original_admissions=cp(m.zero_entry_continuation_policy.source_contracts);}refresh(d);reject(label,d);}
 function parse(body){
  demand(body.split(begin).length===2&&body.split(end).length===2,"Unique cohort markers");
  const a=body.indexOf(begin)+begin.length,b=body.indexOf(end);demand(a<b,"Marker order");
  const raw=body.slice(a,b).trim();demand(!raw.includes("\x60\x60\x60"),"Raw JSON only");
  const x=JSON.parse(raw),keys=["schema","repository","run_id","run_attempt","head","manifest","zero_entry_adoption","entries"];
  demand(x&&typeof x==="object"&&!Array.isArray(x)&&same(Object.keys(x).sort(),keys.sort()),"Admission exact keys");
  demand(typeof x.run_id==="string"&&Number.isInteger(x.run_attempt)&&Array.isArray(x.entries),"Admission exact scalar types");
  demand(x.schema===prepared.zero_entry_continuation_policy.current_admission_schema&&x.repository===fixture.manifest.repository&&x.run_id===String(fixture.run.id)&&x.run_attempt===1&&x.head===fixture.run.head_sha&&same(x.manifest,fixture.manifest_identity)&&same(x.zero_entry_adoption,prepared.zero_entry_continuation_policy.pins.adoption),"Admission original run");
  demand(same(x.entries,out.admission.entries),"Admission exact creation records");return x;
 }
 const wrongKey=cp(out.admission);wrongKey.frozen_manifest=wrongKey.manifest;delete wrongKey.manifest;
 const wrongSchema=cp(out.admission);wrongSchema.schema="FFBA_ROOT_CREATE_FILE_ADMISSIONS_V1";
 const renderBlock=x=>begin+"\n"+JSON.stringify(x,null,2)+"\n"+end;
 const markerMutants=[
  ["missing causal marker",out.raw_admission.replace(begin,"")],
  ["duplicate causal marker",out.raw_admission+"\n"+begin],
  ["reversed causal markers",end+"\n"+JSON.stringify(out.admission)+"\n"+begin],
  ["wrong outer manifest key",renderBlock(wrongKey)],
  ["wrong current admission schema",renderBlock(wrongSchema)],
  ["fenced JSON admission",begin+"\n\x60\x60\x60json\n"+JSON.stringify(out.admission)+"\n\x60\x60\x60\n"+end]
 ];
 for(const [label,body]of markerMutants){let error=null;try{parse(body);}catch(e){error=String(e.message||e);}demand(error!==null,"Accepted marker negative "+label);results.push({label,rejected:true,error});}
 const other="<!-- FFBA_ROOT_CREATE_FILE_ADMISSIONS_V1 -->\n"+JSON.stringify({schema:"FFBA_ROOT_CREATE_FILE_ADMISSIONS_V1",repository:fixture.manifest.repository,run_id:"90000000099",run_attempt:1,head:"c".repeat(40),manifest:{fixture:true},entries:[]})+"\n<!-- /FFBA_ROOT_CREATE_FILE_ADMISSIONS_V1 -->";
 demand(same(parse(other+"\n"+out.raw_admission),out.admission)&&same(parse(out.raw_admission+"\n"+other),out.admission),"Unrelated generic block coexists");
 demand(results.length===91&&results.every(x=>x.rejected),"Exact 91 rejecting fixtures");
 return{schema:"CAUSAL_FOUR_CONTINUATION_TYPED_STATIC_RESULTS_V1",binding_field_counts:[31,36,36,36],admission_fields:8,positive_fixture:true,cohort_delimiters:{begin,end},generic_block_coexistence:{before:true,after:true},base_negative_count:62,policy_negative_count:23,marker_negative_count:6,negative_count:results.length,negative_results:results,all_negative_fixtures_rejected:true,fixture_is_actual_authority:false,repository_mutations_performed:0,native_processes_performed:0};
}
