function preparePhase53IntakeSources(input,I){
 const checks=[],edits={validator:[],launcher:[]};
 const ck=(v,m)=>{if(!v)throw Error(m);checks.push(m);};
 function change(s,b,a,n,label,kind){ck(s.split(b).length-1===n,label+' count');const out=s.split(b).join(a);ck(out.split(a).join(b)===s,label+' inverse');edits[kind].push({label,before:b,after:a,count:n,old_identity:I(s),new_identity:I(out)});return out;}
 let v=input.templateValidator,l=input.templateLauncher;
 ck(I(v).git_blob==='a08758e13afa6ab86de8c209326dcdd9b6557de6','accepted validator bytes');
 ck(I(l).git_blob==='dbfa26b0491215318d2c7ead0a54763d333df1ef','accepted launcher bytes');
 const ve=[
 ['d64b-general85-phase55-high-branch','d64b-general85-phase53-head-lower',4,'lane paths'],
 ['93e07a9feb99d5e56a954f3bea982d5873fe0f6a656aafdb02917c90d32de4d6',input.manifestPin.sha256,1,'manifest pin'],
 ['97325e97061ceef93328e00c77c6415714d23060',input.outcome.immediate_parent,2,'actual immediate parent'],
 ['ced56989b1ceda8d8c39d644c6b5492bd71ebcdf8f2e0b9c4b53035aef442ff3',input.workflowSHA,1,'canonical workflow pin'],
 ['bf39c0652c607a8cbad365a8482b7cdf4c4da5060d2cd460be6264a7ac379b5d',input.reportPin.sha256,1,'actual report pin'],
 ['7de55dff0fbfa0762f2210a624fbec3724b265877283b9b65d9a8f4a6365d4e6',input.receiptPin.sha256,1,'actual receipt pin'],
 [v.split('\n').find(x=>x.startsWith('EXPECTED_ENDPOINTS=')),'EXPECTED_ENDPOINTS='+JSON.stringify(input.endpoints),1,'three exact endpoints'],
 [v.split('\n').find(x=>x.startsWith('EXPECTED_FINALS=')),'EXPECTED_FINALS='+JSON.stringify(input.finals),1,'one exact final'],
 ['P196.N228ClosingPrefix85.Phase55HighBranchExclusions','P196.N228ClosingPrefix85.Phase53HeadLowerBound',1,'named fresh module'],
 ["endpoint_entries_checked']==8","endpoint_entries_checked']==3",1,'three audit count'],
 ['[axioms] 8 endpoints checked','[axioms] 3 endpoints checked',1,'three audit log'],
 ["'endpoints_audited':8","'endpoints_audited':3",1,'gate three audit count'],
 ["'endpoints':8","'endpoints':3",1,'output three audit count'],
 [JSON.stringify(input.oldScope),JSON.stringify(input.scope),1,'necessary head lower bound scope']
 ];
 for(const[b,a,n,k]of ve)v=change(v,b,a,n,k,'validator');
 const vp=I(v),oldInputs=l.split('\n').find(x=>x.startsWith('INPUTS = '));
 l=change(l,'d64b-general85-phase55-high-branch','d64b-general85-phase53-head-lower',3,'lane paths','launcher');
 const inputs={
 'original_artifact.zip':input.outcome.artifact.digest.slice(7),
 'delivery.json':input.deliveryPin.sha256,
 'payload/research/checkpoints/d64b-general85-phase53-head-lower-artifact-validation/validate_artifact.py':vp.sha256,
 'payload/research/checkpoints/d64b-general85-phase53-head-lower/manifest.json':input.manifestPin.sha256,
 'exact_artifact/verification.json':input.reportPin.sha256,
 'exact_artifact/source_bound_receipt.json':input.receiptPin.sha256};
 l=change(l,l.split('\n').find(x=>x.startsWith('INPUTS = ')),'INPUTS = '+JSON.stringify(inputs),1,'six exact inputs','launcher');
 for(const[b,a,n,k]of [
 ['9539667',String(input.outcome.artifact.size_in_bytes),1,'archive byte count'],
 ['b96b40d677b57073c6e50b74730516406b74d0c4',input.outcome.source_commit,2,'canonical source'],
 ['51834856853',String(input.outcome.run_id),2,'canonical run'],
 ['160251871348',String(input.outcome.job_id),2,'canonical job'],
 ['17867521731',String(input.outcome.artifact.id),2,'canonical artifact']])l=change(l,b,a,n,k,'launcher');
 ck(!v.includes('Phase55HighBranch')&&!l.includes('phase55-high-branch'),'all active lane strings rebound');
 ck(Object.keys(inputs).length===6,'six bound inputs');
 ck(input.outcome.counts.closure===89&&input.outcome.counts.baseline===88&&input.outcome.counts.fresh===1&&input.outcome.counts.reused===0,'same closure and exact fresh contract');
 return{schema:'phase53-first-intake-source-preparation-v1',status:'INERT_SOURCE_REVIEW_REQUIRED',validator:v,launcher:l,validator_pin:vp,launcher_pin:I(l),input_pins:inputs,edits,checks_passed:checks.length,checks,operations:{validator_invocations:0,original_artifact_transfers:0,compiler_invocations:0,original_queries:0}};
}
