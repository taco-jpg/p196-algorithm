return function validate(data,H) {
 const checks=[], check=(label,ok)=>checks.push({label,pass:!!ok}),eq=(a,b)=>H.json(a)===H.json(b);
 const a=data.parent,b=data.source,d=data.derivation,c=data.contract,p=data.printer,V=data.variables;
 let t=a;
 for(const op of d.operations){check(op.label+" parent",H.identity(t).sha256===op.before.sha256);let parts=t.split(op.old_text);check(op.label+" occurrences",op.old_text.length>0&&parts.length-1===op.count);t=parts.join(op.new_text);check(op.label+" result",H.identity(t).sha256===op.after.sha256);}
 check("complete forward source",t===b);
 for(const op of [...d.operations].reverse()){for(const x of [...op.output_positions].reverse()){check(op.label+" inverse literal "+x,t.slice(x,x+op.new_text.length)===op.new_text);t=t.slice(0,x)+op.old_text+t.slice(x+op.new_text.length);}check(op.label+" inverse identity",H.identity(t).sha256===op.before.sha256);}
 check("complete original source",t===a);
 function block(s,start,end){const i=s.indexOf(start),j=s.indexOf(end,i+start.length);if(i<0||j<i)throw Error("Missing source helper");return s.slice(i,j);}
 const specs=[["sha256Bytes","function sha256Bytes(","function decode"],["encode","  function encode(","  function decode("],["decode","  function decode(","  const ROOT="],["sameObject","  function sameObject(","  function header("],["header","  function header(","  const files="]],helpers=[];
 for(const [name,start,end]of specs){const x=block(b,start,end);check("unchanged "+name,block(a,start,end)===x);helpers.push({name,...H.identity(x)});}
 const producer=[...p.matchAll(/^\s+\('([^']+)', (package|ROOT|D|STATE|STAGING|ATTEMPT) \/ '([^']+)', (?:workspace|ROOT|STAGING)\),$/gm)].map(m=>({role:m[1],path:V[m[2]]+"/"+m[3]}));
 const decoder=[...b.matchAll(/^\s+\['([^']+)',(PACKAGE|ROOT|D|STATE|STAGING|ATTEMPT)\+'([^']+)'\],?$/gm)].map(m=>({role:m[1],path:V[m[2]]+m[3]}));
 check("23 unique ordered roles",producer.length===23&&decoder.length===23&&new Set(producer.map(x=>x.role)).size===23);
 for(let i=0;i<23;i++)check("role "+i,eq(producer[i],decoder[i])&&eq(producer[i],c.fixed_roles[i]));
 for(const name of ["ROOT","STAGING","PACKAGE"])check(name+" constant",b.includes("const "+name+"='"+V[name]+"';"));
 for(const [name,parent]of [["D","ROOT"],["STATE","D"],["ATTEMPT","D"]])check(name+" relative constant",b.includes("const "+name+"="+parent+"+'"+V[name].slice(V[parent].length)+"';"));
 check("producer identity",H.identity(p).sha256===c.producer_sha256&&H.identity(p).git_blob===c.producer_git_blob&&H.identity(p).bytes===c.producer_bytes);
 check("decoder identity",H.identity(b).sha256===c.decoder_sha256&&H.identity(b).git_blob===c.decoder_git_blob);
 check("exact protocol",b.includes("v.schema==='"+c.protocol+"'")&&p.includes("'schema': '"+c.protocol+"'"));
 check("file bound",c.maximum_file_bytes===2097152&&b.includes("v.maximum_file_bytes===2097152")&&b.includes("v.bytes<=2097152")&&p.includes("MAX_FILE_BYTES = 2 * 1024 * 1024"));
 check("total bound",c.maximum_total_bytes===8388608&&b.includes("v.maximum_total_bytes===8388608")&&b.includes("total+v.bytes<=8388608")&&p.includes("MAX_TOTAL_BYTES = 8 * 1024 * 1024"));
 check("chunk bound",c.chunk_bytes===3072&&b.includes("v.chunk_bytes===3072")&&p.includes("CHUNK_BYTES = 3072"));
 for(const key of ["actual_source_commit","actual_run_id","actual_job_id","actual_run_attempt","actual_original_log_sha256","actual_original_log_bytes","actual_artifact_id","actual_artifact_sha256","actual_artifact_bytes","actual_original_outcome","actual_root_decoder_review_sha256"])check(key+" unbound",c[key]===null);
 for(const key of ["decoder_invocations","original_log_reads","artifact_downloads","archive_scans","proof_calls","subject_calls","fixture_calls"])check(key+" zero",c[key]===0);
 check("source review and actual binding required",c.actual_binding_and_independent_review_required_before_decode===true&&c.matching_independent_source_review_required===true);
 check("no proof inference",b.includes("original_proof_stage_status:'NOT_INFERRED',proof_acceptance:false"));
 const failed=checks.filter(x=>!x.pass);
 return {schema:"p196-checkout-repair1-decoder-source-metadata-checks-v1",status:failed.length?"FAIL":"PASS_SOURCE_METADATA",checks,check_count:checks.length,failed,unchanged_helpers:helpers,operation_count:d.operation_count,replacement_count:d.replacement_count,roles:producer,subject_calls:0,decoder_calls:0,fixture_calls:0,original_log_reads:0,artifact_reads:0,proof_calls:0};
};