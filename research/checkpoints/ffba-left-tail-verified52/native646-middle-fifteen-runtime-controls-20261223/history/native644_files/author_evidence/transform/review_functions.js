(() => {
 const H=eval(load("H_code")),f=load("native644_files"),old=load("native644_predecessor_files"),j=x=>JSON.stringify(x,null,2)+"\n";
 function bodies(s){const a=[...s.matchAll(/^def ([A-Za-z_0-9]+)\(/gm)];return a.map((m,i)=>{let e=i+1<a.length?a[i+1].index:s.indexOf("\nif __name__",m.index);if(e<0)e=s.length;return{name:m[1],header:s.slice(m.index,s.indexOf("\n",m.index)),text:s.slice(m.index,e)};});}
 const notes={
 "run_new_targets.py/verify_original38_pair":"New complete isolated-schema consumer. It rebinds the full161 and154 tuples to current674, requires154 already supplied by original643 and161 absent from prior origins, checks the exact original member/relative/size/CRC/hash/mode records, all six actual raw archive fields, current canonical readonly files and exactly two files/170442 bytes. The emitted row is not assumed to have ordinal/provenance fields. No runtime, archive or compiler is opened here.",
 "run_new_targets.py/verify_providers":"The same pinned script/input-manifest/typed receipt/zero-counter/same-job/member-hash guards now admit exactly ordered original643 and original38. Isolated161 dispatches to its complete helper before any primary-only runtime access. Primary340 keeps all prior suffix/prefix/CRC/hash/path/runtime checks. Duplicate modules are rejected and exact union341 is required; the same whole function also supplies the final postbinding check.",
 "run_new_targets.py/validate_authority":"Only fixed current counts674/341/37/224 and diagnostic labels change. Every selected tuple matches current authority; accepted imports precede their users, all pending modules are absent from authority, and the exact recursive accepted dependency set must equal the supplied closure.",
 "run_new_targets.py/run":"Current identities, count labels,267234216 proof bytes,682 staged files and primary runtime custody are updated. The strict builder/verifier flow is inherited: attempt each pending target once in order, require original compile plus same-object kernel success and full public audit names, retain partial-prefix evidence, and rehash accepted sources/objects, current sources, runtime tools and same-run predecessor objects. Both providers are postbound. No accepted compilation/replay or automatic acceptance/retry is introduced.",
 "run_new_targets.py/main":"Adds required copy161-work to the explicit provider roots. All canonical/fresh/disjoint checks cover both provider outputs and both input siblings. Existing runtime/native work separation and sole run dispatch remain.",
 "restore_runtime36.py/restore":"Admits the two-provider plan but requires runtime only on original643 and absent from original38. Current674 and actual original643 transport labels are updated. All saved-ZIP, same-job receipt, installer identity, fixed runtime manifest/tool hashes, resource checks and postbinding logic remain. No additional runtime download, compiler or checker call is introduced.",
 "restore_runtime36.py/main":"Only the primary argument/diagnostic label changes from copy642-work to copy643-work. Complete canonical/fresh/disjoint handling and restore dispatch remain.",
 "validate_static.py/main":"Changes the allowed ordered provider set to original643/original38. The generic sibling/input-manifest and future AST loops check both exact sets. Every real memory/cgroup/tmpfs/disk, platform, runtime-freshness, evidence and failure guard remains literal."
 };
 const rows=[];
 for(const path of ["run_new_targets.py","restore_runtime36.py","validate_static.py"]){
  const before=Object.fromEntries(bodies(old[path]).map(x=>[x.name,x]));
  for(const b of bodies(f[path])){const a=before[b.name],literal=!!a&&a.text===b.text,note=notes[path+"/"+b.name];if(!literal&&!note)throw Error("Unreviewed changed function");
   rows.push({path,name:b.name,header:b.header,current:H.id(b.text),previous:a?H.id(a.text):null,literal,complete_current_body:b.text,complete_prior_body:a?a.text:null,finding:note||(literal?"The complete body is byte-identical to the full Cap7781-reviewed predecessor. Existing behavior and all failure paths are adopted without execution.":null),status:"AUTHOR_COMPLETE_STATIC_BODY_REVIEW_UNEXECUTED"});
  }
 }
 if(rows.length!==30||rows.filter(x=>x.literal).length!==22)throw Error("Function count");
 f["author_evidence/complete_function_review.json"]=j({schema:"p196-native644-complete-thirty-functions/v1",status:"AUTHOR_FULL_SOURCE_REVIEW_COMPLETE",complete_functions:30,literal_functions:22,changed_existing_functions:7,new_functions:1,functions:rows,adopted_full_predecessor_report:H.id(f["adopted_peers/native643_cap7781_review.json"]),subject_execution:false,python_AST_execution:false});
 f["author_evidence/transform/preserve_predecessor.js"]=load("native644_preserve_predecessor_code")+"\n";
 f["author_evidence/transform/review_functions.js"]=load("native644_function_review_code")+"\n";
 f["author_evidence/recovery_checkpoint_transport.json"]=load("native644_recovery_patch_index_text");
 store("native644_function_review",rows);store("native644_files",f);
 return{functions:30,literal:22,changed_existing:7,new:1,file_count:Object.keys(f).length};
})
