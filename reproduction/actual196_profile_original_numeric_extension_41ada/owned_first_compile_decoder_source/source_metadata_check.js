return function validateOriginalNumericExtensionDecoder(raw,H) {
  const checks=[];
  const ok=(label,value)=>{checks.push({label,pass:!!value});if(!value)throw Error(label);};
  const eq=(a,b)=>JSON.stringify(H.canonical(a))===JSON.stringify(H.canonical(b));
  const contract=JSON.parse(raw.contract), derivation=JSON.parse(raw.derivation), producerContract=JSON.parse(raw.producer_contract);
  const parentPeer=JSON.parse(raw.parent_peer), parentContract=JSON.parse(raw.parent_contract), plan=JSON.parse(raw.hosted_plan), manifest=JSON.parse(raw.hosted_manifest);
  const ids=Object.fromEntries(Object.entries(raw).map(([name,body])=>[name,H.identity(body)]));
  ok('exact accepted parent decoder',ids.parent.git_blob==='42b0bbd7758c85c22f688f4717fde2c3a9cef83b'&&ids.parent.sha256==='76d7814ba0234c9e2191ff8b791b551bdb0c5a66d2d995e0ab9e00ae9674bdd6'&&ids.parent.bytes===11378);
  ok('exact accepted parent contract',ids.parent_contract.git_blob==='e24ebc878bf40197f506b7c551c9e68b7d7fa829');
  ok('exact accepted parent review',ids.parent_peer.git_blob==='ade1ee8c05f60d53806d1769836b3e0596778f13'&&parentPeer.status==='PASS_PROFILE_FACTORED_NUMERIC_CORRESPONDENCE_OWNED_FIRST_COMPILE_STDOUT_DECODER_SOURCE'&&parentPeer.decoder_sha256===ids.parent.sha256);
  ok('matching derived decoder identity',eq(ids.decoder,derivation.derived_decoder)&&contract.decoder_sha256===ids.decoder.sha256&&contract.decoder_git_blob===ids.decoder.git_blob);
  ok('matching producer identity',eq(ids.producer,producerContract.producer)&&contract.producer_sha256===ids.producer.sha256&&contract.producer_git_blob===ids.producer.git_blob&&contract.producer_bytes===ids.producer.bytes);
  ok('hosted source manifest binding',ids.hosted_manifest.sha256===contract.source_manifest_sha256&&ids.hosted_plan.sha256===contract.plan_sha256);
  const row=manifest.files.find(r=>r.path==='print_retained_diagnostics.py');
  ok('exact producer at hosted source',!!row&&row.sha256===ids.producer.sha256&&row.git_blob===ids.producer.git_blob&&row.bytes===ids.producer.bytes);
  ok('source-only hosted identity',contract.hosted_source_commit==='3fcea8e12b5e01ca415438c28d79ff86c2d5f6fd'&&contract.hosted_source_commit===producerContract.hosted_source_commit&&contract.hosted_prefix===plan.package);
  let transformed=raw.parent,total=0;
  for(const [index,op] of derivation.operations.entries()){
    ok('nonempty exact replacement:'+index,op.before.length>0&&op.after.length>0);
    ok('prior source digest:'+index,H.identity(transformed).sha256===op.previous_sha256);
    const offsets=[];for(let at=0;(at=transformed.indexOf(op.before,at))!==-1;at+=op.before.length)offsets.push(at);
    ok('exact replacement positions:'+index,eq(offsets,op.offsets_before)&&offsets.length===op.replacements);
    transformed=transformed.split(op.before).join(op.after);
    ok('result source digest:'+index,H.identity(transformed).sha256===op.result_sha256);
    total+=op.replacements;
  }
  ok('five operations twelve substitutions',derivation.operations.length===5&&total===12&&derivation.operation_count===5&&derivation.literal_substitutions===12);
  ok('exact forward source',transformed===raw.decoder);
  for(const [index,op] of [...derivation.operations].reverse().entries()){
    ok('exact inverse count:'+index,transformed.split(op.after).length-1===op.replacements);
    transformed=transformed.split(op.after).join(op.before);
  }
  ok('complete exact inverse',transformed===raw.parent);
  function helper(source,name){
    const token='function '+name+'(',start=source.indexOf(token);
    ok('unique helper token:'+name,start>=0&&source.indexOf(token,start+1)===-1);
    const at=source.indexOf('{',start);let depth=0,quote=null,escape=false;
    for(let j=at;j<source.length;j++){
      const c=source[j];
      if(quote){if(escape)escape=false;else if(c==='\\')escape=true;else if(c===quote)quote=null;continue;}
      if(c==="'"||c==='"'||c===String.fromCharCode(96)){quote=c;continue;}
      if(c==='{')depth++;else if(c==='}'&&--depth===0)return source.slice(source.lastIndexOf('\n',start-1)+1,j+1)+'\n';
    }throw Error('Unterminated helper');
  }
  ok('five preserved byte helpers',derivation.unchanged_helpers.length===5&&eq(derivation.unchanged_helpers,parentPeer.unchanged_helpers));
  for(const expected of derivation.unchanged_helpers){
    const a=helper(raw.parent,expected.name),b=helper(raw.decoder,expected.name),identity=H.identity(b);
    ok('byte-identical helper:'+expected.name,a===b&&identity.sha256===expected.sha256&&identity.git_blob===expected.git_blob&&identity.bytes===expected.bytes);
  }
  const dr={ROOT:raw.decoder.match(/const ROOT='([^']+)';/)[1]};
  dr.D=dr.ROOT+raw.decoder.match(/const D=ROOT\+'([^']+)';/)[1];
  dr.STATE=dr.D+raw.decoder.match(/const STATE=D\+'([^']+)';/)[1];
  dr.STAGING=raw.decoder.match(/const STAGING='([^']+)';/)[1];
  dr.ATTEMPT=dr.D+raw.decoder.match(/const ATTEMPT=D\+'([^']+)';/)[1];
  dr.PACKAGE=raw.decoder.match(/const PACKAGE='([^']+)';/)[1];
  const pr={ROOT:raw.producer.match(/^ROOT = Path\('([^']+)'\)/m)[1]};
  pr.D=pr.ROOT+'/'+raw.producer.match(/^D = ROOT \/ '([^']+)'/m)[1];
  pr.STATE=pr.D+'/'+raw.producer.match(/^STATE = D \/ '([^']+)'/m)[1];
  pr.STAGING=raw.producer.match(/^STAGING = Path\('([^']+)'\)/m)[1];
  pr.ATTEMPT=pr.D+'/'+raw.producer.match(/^ATTEMPT = D \/ '([^']+)'/m)[1];
  pr.package='/home/runner/work/p196-algorithm/p196-algorithm/'+raw.producer.match(/^PACKAGE = '([^']+)'/m)[1];
  const decoderRoles=[...raw.decoder.matchAll(/^\s*\['([^']+)',([A-Z]+)\+'([^']+)'\]/gm)].map(m=>({role:m[1],path:dr[m[2]]+m[3]}));
  const producerRoles=[...raw.producer.matchAll(/^\s*\('([^']+)', ([A-Za-z]+) \/ '([^']+)', ([A-Za-z]+)\),/gm)].map(m=>({role:m[1],path:pr[m[2]]+'/'+m[3],root_alias:m[2],relative_path:m[3],allowed_root:m[4]}));
  ok('exactly twenty-three distinct roles',decoderRoles.length===23&&producerRoles.length===23&&contract.fixed_roles.length===23&&producerContract.roles.length===23&&new Set(decoderRoles.map(r=>r.role)).size===23);
  for(let n=0;n<23;n++){
    ok('ordered decoder contract role:'+n,eq(decoderRoles[n],contract.fixed_roles[n]));
    ok('ordered producer decoder path:'+n,eq(decoderRoles[n],{role:producerRoles[n].role,path:producerRoles[n].path}));
    const expected={role:producerRoles[n].role,root_alias:producerRoles[n].root_alias,relative_path:producerRoles[n].relative_path,allowed_root:producerRoles[n].allowed_root};
    ok('ordered producer contract role:'+n,eq(expected,producerContract.roles[n]));
  }
  for(const [name,value] of Object.entries(producerContract.roots)){
    const expected=name==='package'?'/home/runner/work/p196-algorithm/p196-algorithm/'+value:value;
    ok('fixed producer root:'+name,pr[name]===expected);
  }
  ok('exact new protocol',raw.decoder.includes("v.schema==='"+producerContract.frame_schema+"'")&&raw.producer.includes("'schema': '"+producerContract.frame_schema+"'"));
  ok('exact decoded-result schema',raw.decoder.includes("schema:'"+producerContract.decoded_schema+"'"));
  ok('exact new function',raw.decoder.includes('function '+contract.decoder_function+'(log)'));
  ok('explicit source limit changes',derivation.operations[3].before==='2097152'&&derivation.operations[3].after==='4194304'&&derivation.operations[4].before==='8388608'&&derivation.operations[4].after==='16777216');
  ok('bounded source limits',(raw.decoder.match(/4194304/g)||[]).length===2&&(raw.decoder.match(/16777216/g)||[]).length===2&&!raw.decoder.includes('2097152')&&!raw.decoder.includes('8388608'));
  ok('bounded producer limits',raw.producer.includes('MAX_FILE_BYTES = 4 * 1024 * 1024')&&raw.producer.includes('MAX_TOTAL_BYTES = 16 * 1024 * 1024')&&raw.producer.includes('CHUNK_BYTES = 3072'));
  for(const field of ['maximum_file_bytes','maximum_total_bytes','chunk_bytes'])ok('matching declared limit:'+field,contract[field]===producerContract[field]);
  ok('exact limits',contract.maximum_file_bytes===4194304&&contract.maximum_total_bytes===16777216&&contract.chunk_bytes===3072);
  ok('same logical roles as consumed parent',eq(parentContract.fixed_roles.map(x=>x.role),contract.fixed_roles.map(x=>x.role)));
  ok('actual source unbound',contract.source_only===true&&contract.execution_authorized===false&&contract.status==='SOURCE_ONLY_ACTUAL_EXECUTION_UNBOUND'&&contract.original_intake_owner==='Root');
  for(const name of ['actual_source_commit','actual_run_id','actual_job_id','actual_run_attempt','actual_original_log_sha256','actual_original_log_bytes','actual_artifact_id','actual_artifact_sha256','actual_artifact_bytes','actual_original_outcome','actual_root_decoder_review_sha256'])ok('future actual remains null:'+name,contract[name]===null);
  ok('independent review and actual binding required',contract.actual_binding_and_independent_review_required_before_decode===true);
  for(const name of ['decoder_invocations','original_log_reads','artifact_downloads','archive_scans','proof_calls'])ok('no original action:'+name,contract[name]===0);
  ok('no inherited Factored scope',!raw.decoder.includes('factored_numeric_correspondence')&&!raw.decoder.includes('FactoredNumericCorrespondence')&&!raw.decoder.includes('factored-numeric-correspondence'));
  return {schema:'p196-original-numeric-extension-owned-decoder-author-metadata-result-v1',status:'PASS_AUTHOR_SOURCE_METADATA_ONLY',independent_review:false,checks:checks.length,failed:0,check_results:checks,source_identities:ids,exact_operations:5,exact_substitutions:12,unchanged_helpers:5,fixed_roles:23,subject_source_evaluations:0,AST_calls:0,decoder_invocations:0,fixture_calls:0,original_log_reads:0,artifact_downloads:0,archive_scans:0,compiler_calls:0,checker_calls:0,proof_calls:0,ref_changes:0};
};