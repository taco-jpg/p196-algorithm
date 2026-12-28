return function inspectCurrentDerivations(input,H) {
 const {derivations,files,raws,donor_manifest}=input,rows=[];let operations=0,substitutions=0;
 const norm=x=>Array.isArray(x)?x.map(norm):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,norm(x[k])])):x;
 const eq=(id,a,b)=>rows.push({id,status:JSON.stringify(norm(a))===JSON.stringify(norm(b))?"PASS":"FAIL",actual:a,expected:b});
 const P=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
 const dm=Object.fromEntries(donor_manifest.files.map(x=>[x.path,x]));
 for(const d of derivations.derivations){
   const label="derivation/"+d.path;
   eq(label+"/donor_descriptor",d.donor,dm[d.path]?P(dm[d.path]):null);
   eq(label+"/current_descriptor",d.result,files[d.path].pin);
   eq(label+"/donor_commit",d.donor_commit,derivations.donor.commit);
   let current=raws[d.donor.git_blob];const original=current;
   const stages=[];
   for(let i=0;i<d.operations.length;i++){
     const o=d.operations[i],at=label+"/operation/"+i;operations++;substitutions+=o.count;
     eq(at+"/before",H.pinText(current),o.before);
     const parts=current.split(o.from);eq(at+"/occurrences",parts.length-1,o.count);
     const positions=[];let rebuilt=parts[0];
     for(let j=1;j<parts.length;j++){positions.push(rebuilt.length);rebuilt+=o.to+parts[j];}
     eq(at+"/result_offsets",positions,o.result_offsets);
     eq(at+"/after",H.pinText(rebuilt),o.after);
     stages.push({before:current,after:rebuilt,o});current=rebuilt;
   }
   eq(label+"/exact_current_text",current===raws[d.result.git_blob],true);
   let inverse=current;
   for(let i=stages.length-1;i>=0;i--){
     const {o,before}=stages[i];let match=true;
     for(const offset of [...o.result_offsets].sort((a,b)=>b-a)){if(inverse.slice(offset,offset+o.to.length)!==o.to){match=false;break;}inverse=inverse.slice(0,offset)+o.from+inverse.slice(offset+o.to.length);}
     eq(label+"/inverse/"+i+"/positions_and_prior_bytes",match&&inverse===before,true);
   }
   eq(label+"/exact_inverse_donor",inverse===original,true);
 }
 eq("derivation/program_count",derivations.derivations.length,10);
 eq("derivation/changed_program_count",derivations.derivations.filter(x=>x.operations.length).length,9);
 eq("derivation/operation_count",operations,78);
 eq("derivation/substitution_count",substitutions,133);
 return {schema:"p196.independent.uniform_residue_parity.current_derivation_checks.v1",scope:"Exact source-string transformations and positional inverses only; no subject evaluation.",rows,pass:rows.filter(x=>x.status==="PASS").length,fail:rows.filter(x=>x.status==="FAIL").length,programs:10,operations,substitutions,subject_calls:0,prior_validators_replayed:0};
};