function deriveHeadsWorkflow(I,textPin){
 let t=I.baseline;const groups=[];
 function change(label,b,a,expected){if(b===a)return;const offsets=[];for(let p=0;(p=t.indexOf(b,p))>=0;p+=b.length)offsets.push(p);
 if(!offsets.length||(expected!==undefined&&offsets.length!==expected))throw Error("workflow edit "+label+" "+offsets.length);
 groups.push({label,before:b,after:a,occurrences:offsets.map((p,i)=>({before_start_utf16:p,after_start_utf16:p+i*(a.length-b.length)}))});
 for(let i=offsets.length-1;i>=0;i--)t=t.slice(0,offsets[i])+a+t.slice(offsets[i]+b.length);}
 const block=I.baseline.match(/(?<=          sparse-checkout: \|\n)(?:            \/[^\n]*\n)+/);
 if(!block)throw Error("full sparse selectors");
 change("complete exact runtime selectors",block[0],I.paths.map(p=>"            /"+p+"\n").join(""),1);
 const old=I.old,C=I.config;
 change("branch artifact and output-root identity","e8-seam-heads-left624-source-prepare01",C.branch.slice("research/".length));
 change("control directory identity","research/ci/e8_seam_heads_left624_source_prepare01_v1",C.controls);
 change("private checkout identity","e8-seam-heads-left624-checkout","e8-heads-source02-seam625-checkout");
 change("exact outer-plan digest",old.sha256,I.outer_pin.sha256,1);
 change("actual restored input directory","accepted_left624","accepted_seam625");
 change("source plan filename","seam_heads_left62401_source_pins.json","heads_source02_seam62501_source_pins.json",1);
 change("source evidence directory","evidence/seam_heads_left62401/","evidence/heads_source02_seam62501/",1);
 const prefix="            $"+"{{ github.workspace }}/e8-heads-source02-seam625-checkout/";
 change("exclude accepted Seam from source fallback",prefix+"research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/EightBulkPhaseSevenLeftCropSeam.lean\n","",1);
 const c458=prefix+"research/ci/e8_prefix_certificate_recovery/intake_after_scalar_moving622_c458_history.py\n";
 change("preserve adjacent historical df79 source fallback",c458,c458+prefix+"research/ci/e8_prefix_certificate_recovery/intake_after_scalar_moving622_df79_history.py\n",1);
 change("current scope display","E8 Seam and Heads LEFT624 source preparation 01","E8 Heads SOURCE02 Seam625 source preparation 01",1);
 change("current input guard display","Actual distinct LEFT624 and native-result dispatch","Actual distinct Seam625 and native-result dispatch",1);
 change("current restore step display","Restore the exact existing distinct LEFT624 input","Restore the exact existing distinct Seam625 input",1);
 change("current stage step display","Stage Seam and Heads over the exact original distinct LEFT624","Stage Seam and Heads over the exact original distinct Seam625",1);
 change("single source stage display","Stage Seam and Heads over the exact original distinct Seam625","Stage repaired Heads over the exact admitted Seam625",1);
 change("current scope summary","Seam/Heads source preparation status:","Heads SOURCE02 source preparation status:",1);
 change("preserved successful-source outcome marker","POSTSEVEN_LATE_SOURCE_PREPARATION_AND_PRESERVATION_PASS","HEADS_SOURCE02_SOURCE_PREPARATION_AND_PRESERVATION_PASS",2);
 return {text:t,pin:textPin(t),groups};
}