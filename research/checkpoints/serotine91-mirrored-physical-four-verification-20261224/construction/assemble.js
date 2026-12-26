function assembleSuffixThreeController(I) {
 const P=pinText,J=v=>JSON.stringify(v,null,2)+"\n";
 const b=I.baseline,original=b.payload_files;
 const checks=[],check=(name,pass,evidence)=>{checks.push({name,passed:!!pass,...(evidence===undefined?{}:{evidence})});if(!pass)throw Error(name)};
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 check("Exact genuine original230 baseline",Object.keys(original).length===230&&b.payload_tree.root==="f8338c44b81cab1fec50a65cfe18af90a30582d2");
 check("Actual published884 directory binds frozen baseline",I.baseline_actual_binding.status==="EXACT_ACTUAL_884_DIRECTORY_MATCHES_FROZEN_F833"&&I.baseline_actual_binding.candidate==="884f6d51c1f106dbb0c8ba17a7096813020dd21c"&&I.baseline_actual_binding.payload_tree===b.payload_tree.root);
 const sourcePart=suffixThreeSources(b,I.eight_one_repair_raw,I.eight_one_review_raw);
 const context=buildPhysical4PrefixContext(I.original_raw_files,I.custody_manifest_raw,I.custody_directory,I.root_admission_raw,I.prefix_peer_raw);
 const prefix=bindActualRootPrefixAdmission(bindOriginalCustodyToPrefixAdapter(derivePhysical4PrefixAdapter(I.tenseven_prefix_adapter_raw)));
 const active=finalizeSuffixInput(sourcePart,context);
 const controls=deriveSuffixControls(b,active,prefix.raw,context.raw);
 const current=deriveSuffixSupport(b,controls),files=current.files;
 const oldProjection=JSON.parse(original["PREPARATION_PROJECTION.json"]);
 const receipts=modelPhysical4PrefixReceipts(context,oldProjection.accepted_context_receipt);
 const projection={schema:"p196-physical4-suffix3-data-only-preparation-projection-v1",status:"EXACT_RECEIPT_PROJECTION_WITH_REAL_PYTHON_DATA_CHECK",
  scope:current.scope,accepted_context_receipt:oldProjection.accepted_context_receipt,
  copy_receipt_projection:oldProjection.copy_receipt_projection,prefix_validation:receipts.validation,prefix_copy:receipts.copy,
  qualification:receipts.qualification,control_file_order:"Python Path component order",author_native_executions:0,provider_original_acquisitions:0};
 files["PREPARATION_PROJECTION.json"]=J(projection);
 const prepared=suffixThreePreparationModel(files);
 files["PREPARED_CONTROL.json"]=prepared.raw;
 const actualPython=JSON.parse(I.python_report_raw);
 check("Actual Python data-only report passed",actualPython.status==="PASS_AST_SOURCE_ORIGINAL_CONTEXT_PREFIX_ADMISSION_AND_CONTROL_SERIALIZATION"&&actualPython.check_count===255&&actualPython.protected_function_count===70);
 check("Actual Python serialization matches final prepared model",same(actualPython.prepared_control,P(prepared.raw)));
 check("Actual Python binary-fixture qualification explicit",actualPython.binary_descriptor_fixtures.length===5&&actualPython.binary_descriptor_fixtures.every(x=>x.actual_body_read===false)&&actualPython.native_executions===0&&actualPython.provider_original_acquisitions===0&&actualPython.ref_mutations===0);
 check("Actual current source3/full6/old4/closure7",same(current.scope,{new_module_count:3,new_endpoint_count:6,new_native_processes:9,old_module_count:4,old_native_processes:0,project_import_closure_count:7}));
 check("Current prefix source is not a new target",!current.moduleOrder.includes(context.module.module)&&current.oldOrder.includes(context.module.module));
 check("Actual current independent review15092 is first authority",current.authority.modules[0].reviews[0].pin.git_blob==="15092d3341700291511f573dd15b752d8b04bade");
 check("Exactly3 distinct active source review records",new Set(current.authority.modules.flatMap(x=>x.reviews.map(y=>y.pin.git_blob))).size===3);
 check("All source full audits unchanged from original",current.moduleOrder.every(n=>files["audits/"+n.split(".").at(-1)+".lean.txt"]===original["audits/"+n.split(".").at(-1)+".lean.txt"]));
 for(const name of current.moduleOrder.slice(1))check("Unchanged later source "+name,files["sources/"+name.split(".").at(-1)+".lean.txt"]===original["sources/"+name.split(".").at(-1)+".lean.txt"]);
 const prefixName="original-physical4-r2/";
 for(const [name,raw]of Object.entries(I.original_metadata_raw)){
   const originalEntry=I.custody_directory.find(x=>x.name===name);
   check("Exact original custody metadata "+name,!!originalEntry&&P(raw).git_blob===originalEntry.sha&&P(raw).bytes===originalEntry.size);
   files[prefixName+name]=raw;
 }
 const refs={};
 const originalObject="r91-mirrored-physical-four-run/work/"+context.module.module.replaceAll(".","/")+".olean";
 refs[prefixName+"actual/"+originalObject]={...context.module.object,commit:context.spec.custody.commit,path:context.module.material[".olean"].path,role:"GENUINE_ORIGINAL_PREFIX_BINARY_NOT_READ_BY_AUTHOR"};
 refs[prefixName+"ORIGINAL_JOB_LOG.txt"]={...context.spec.custody.original_log,commit:context.spec.custody.commit,path:context.spec.custody.prefix+"/ORIGINAL_JOB_LOG.txt",role:"GENUINE_CLOSED_ORIGINAL_LOG_NO_REACQUISITION"};
 check("Actual53 original custody files retained",Object.keys(files).filter(x=>x.startsWith(prefixName)&&!x.endsWith("ROOT_PREFIX1_ADMISSION.json")&&!x.endsWith("INDEPENDENT_PREFIX1_REVIEW.json")).length+Object.keys(refs).length===53);
 files["suffix3/ACTUAL_BASELINE_BINDING.json"]=J(I.baseline_actual_binding);
 files["suffix3/EIGHT_ONE_SOURCE_REVIEW_REPRODUCTION.json"]=J({review:P(I.eight_one_review_raw),source_packet:P(I.eight_one_repair_raw),status:"ACTUAL_INDEPENDENT132_PLUS10_ROOT_REPLAY_MATCHED",original_failed_source:context.originalControl.modules[1].source_sha256,repaired_source:current.input.modules[0].source_sha256,native_executions:0});
 files["suffix3/ACTUAL_PYTHON_REPORT.json"]=I.python_report_raw;
 files["suffix3/author_data_check.py"]=I.python_program_raw;
 files["suffix3/AUTHOR_HARNESS_HISTORY.json"]=J(I.python_harness_history);
 files["suffix3/ORIGINAL_CUSTODY_REFERENCE_MAP.json"]=J({commit:context.spec.custody.commit,prefix:context.spec.custody.prefix,manifest:context.spec.custody.manifest,original53_preserved:true,original46_exact_members:JSON.parse(I.custody_manifest_raw).members.filter(x=>x.status==="EXACT"),original31_absences:JSON.parse(I.custody_manifest_raw).members.filter(x=>x.status==="ABSENT"),binary_and_whole_log_refs:refs,Root_admission:context.spec.root_admission,independent_original_review:context.spec.independent_review});
 files["CURRENT_PHYSICAL_SOURCE_INVENTORY.json"]=J({schema:"p196-physical4-suffix3-current-source-inventory-v1",status:"EXACT_CURRENT3_FULL6_PLUS_ROOT_ACCEPTED_PREFIX1",source_rows_in_topological_order:current.input.modules,old_modules:current.oldOrder,scope:current.scope,original4_full8_custody:context.spec.custody,accepted_prefix1:context.spec.root_admission,current_native_executions:0,old_native_executions:0});
 files["README.md"]="# Physical4 suffix-three verification\n\nThis inactive controller compiles only EightOne R1, FourNineInlet and SevenFiveReturn, with six complete endpoint audits and nine new native stages. The original MirroredNext prefix is copied from its genuine accepted original object. Foundation, QNine and Inlet remain unchanged accepted imports; all four copied modules execute zero native stages.\n\nRoot acceptance 7a7546a5 and independent original review e6c8c3f1 bind the exact original4/full8 failed run, original old3 context, the successful prefix1/full2 and the excluded EightOne failure plus unattempted final2. The full53-file custody is preserved; original acquisition remains closed log1/archive0. The two controls retain their different UTF-8 and ASCII encodings.\n\nEightOne changes only the independently reviewed33-byte Nat.zero_add normalization. Its full2 public API/audit and both later source/audit pairs remain exact. There are exactly three active source review records. All230 earlier payload bodies remain byte-for-byte in current locations or explicit history.\n\nThe existing native dispatch, engine, runtime hydration and8GiB/1200s/j1 limits are unchanged. New copy-only prefix validation and current scope/authority adaptations are recorded as exact reversible recipes. Preparation uses Python Path-component ordering. The actual author Python check validates source/context/admission data and exact serialization; explicit descriptor fixtures qualify unread binary/trace bodies. Hosted pin() and fetch/copy validate real bytes before any new proof process.\n\nRoot alone publishes a candidate, activates and collects the new original. Required primary is ee4dfb234507c43ac1dc2dddc8716d7a3c4ac318, with the existing branch expected at884f6d51c1f106dbb0c8ba17a7096813020dd21c. Independent controller review and Root activation metadata belong outside the strict payload.\n";
 return{files,refs,checks,sourcePart,current,context,prefix,prepared,projection,receipts};
}
