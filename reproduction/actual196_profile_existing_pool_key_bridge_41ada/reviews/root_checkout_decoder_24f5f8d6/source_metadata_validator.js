function reviewExistingPoolDecoder(x,H){
const checks=[];const ok=(label,v)=>{checks.push({label,pass:!!v});if(!v)throw Error(label);};const B=s=>unescape(encodeURIComponent(s)).length;
const q=x.request,e=q.expected,c=x.contract,s=x.source,p=x.parent,m=x.manifest,d=x.derivation;
ok('current decoder identity',H(s)===e.decoder_sha256&&B(s)===11424&&e.decoder_git_blob==='0a4dfacc0aa5990aba258eef6dd95e04cf1dc3ee');
ok('accepted parent source',H(p)===d.parent.sha256&&H(p)===x.parentPeer.decoder_sha256&&x.parentPeer.status==='PASS_PROFILE_ORIGINAL_NUMERIC_EXTENSION_CHECKOUT_REPAIR1_OWNED_COMPILE_STDOUT_DECODER_SOURCE'&&x.parentPeer.source_only===true);
const allowed=[
['decodeOriginalNumericExtensionCheckoutRepair1OwnedDiagnostics','decodeExistingPoolCongruenceRepair1CheckoutOwnedDiagnostics',1],
['reproduction/actual196_profile_original_numeric_extension_41ada/hosted_checkout_repair1_compile','reproduction/actual196_profile_existing_pool_key_bridge_41ada/hosted_congruence_repair1_checkout_compile',1],
['profile_original_numeric_extension/checkout_repair1_compile','profile_existing_pool_key_bridge/compile_repair_0001_checkout',1],
['hosted_checkout_repair1_compile','hosted_checkout_compile',1],
['/tmp/p196_profile_original_numeric_extension_checkout_repair1_compile_staging','/tmp/p196_profile_existing_pool_key_bridge_compile_repair_0001_checkout_staging',1],
['ProfileOriginalNumericExtension','ProfileExistingPoolKeyBridge',2],
['p196-profile-original-numeric-extension-checkout-repair1-owned-original-stage-stdout','p196-profile-existing-pool-key-bridge-repair1-checkout-owned-original-stage-stdout',2],
['4194304','2097152',2],['16777216','8388608',2]];
const pos=(s,t)=>{const a=[];let i=0;while((i=s.indexOf(t,i))>=0){a.push(i);i+=t.length;}return a;};
ok('nine operations',d.operations.length===9&&d.operation_count===9&&d.exact_inverse===true);
let w=p,n=0;for(let i=0;i<9;i++){const a=allowed[i],z=d.operations[i];ok('permitted operation '+i,z.old_text===a[0]&&z.new_text===a[1]&&z.count===a[2]);ok('before identity '+i,H(w)===z.before.sha256&&B(w)===z.before.bytes);ok('before positions '+i,JSON.stringify(pos(w,z.old_text))===JSON.stringify(z.input_positions)&&z.input_positions.length===z.count);w=w.split(z.old_text).join(z.new_text);ok('after identity '+i,H(w)===z.after.sha256&&B(w)===z.after.bytes);ok('after positions '+i,JSON.stringify(pos(w,z.new_text))===JSON.stringify(z.output_positions));n+=z.count;}
ok('entire derivative exact',w===s&&n===13&&d.replacement_count===13);
for(let i=8;i>=0;i--){const z=d.operations[i];ok('inverse count '+i,pos(w,z.new_text).length===z.count);w=w.split(z.new_text).join(z.old_text);}ok('entire inverse exact',w===p);
const pins=[];for(const name of ['sha256Bytes','encode','decode','sameObject','header']){const marker=(name==='sha256Bytes'?'':'  ')+'function '+name+'(',a=s.indexOf(marker),b=p.indexOf(marker);const next=name==='sha256Bytes'?'\nfunction ':name==='encode'?'\n  function decode':name==='decode'?'\n  const ROOT':name==='sameObject'?'\n  function header':'\n  const files';const u=s.slice(a,s.indexOf(next,a)).trimEnd(),v=p.slice(b,p.indexOf(next,b)).trimEnd();ok('unchanged byte helper '+name,a>=0&&b>=0&&u===v);pins.push({name,sha256:H(u),bytes:B(u)});}
const ROOT='/workspace/scratch/41adaf5a294f',D=ROOT+'/profile_existing_pool_key_bridge/compile_repair_0001_checkout',STATE=D+'/hosted_checkout_compile',STAGING='/tmp/p196_profile_existing_pool_key_bridge_compile_repair_0001_checkout_staging/ProfileExistingPoolKeyBridge/attempt_0001',ATTEMPT=D+'/compile_history/ProfileExistingPoolKeyBridge/attempt_0001',PACKAGE='/home/runner/work/p196-algorithm/p196-algorithm/'+c.hosted_prefix,base={ROOT,D,STATE,STAGING,ATTEMPT,PACKAGE,package:PACKAGE};
const roles=[...s.matchAll(/\['([^']+)',([A-Z]+)\+'([^']+)'\]/g)].map(z=>({role:z[1],path:base[z[2]]+z[3]}));
const prod=[...x.producer.matchAll(/\('([^']+)', (package|STATE|D|STAGING|ATTEMPT) \/ '([^']+)', (workspace|ROOT|STAGING)\)/g)].map(z=>({role:z[1],path:base[z[2]]+'/'+z[3]}));
ok('23 ordered roles',roles.length===23&&prod.length===23&&c.fixed_roles.length===23&&e.fixed_roles===23);
for(let i=0;i<23;i++)ok('role and exact path '+i,roles[i].role===prod[i].role&&roles[i].path===prod[i].path&&roles[i].role===c.fixed_roles[i].role&&roles[i].path===c.fixed_roles[i].path);
ok('producer exact raw identity',H(x.producer)===e.producer_sha256&&c.producer_sha256===e.producer_sha256&&B(x.producer)===6691);
for(const[k,v]of Object.entries({maximum_file_bytes:2097152,maximum_total_bytes:8388608,chunk_bytes:3072}))ok('numeric limit '+k,c[k]===v&&e[k]===v);
ok('producer limits',x.producer.includes('MAX_FILE_BYTES = 2 * 1024 * 1024')&&x.producer.includes('MAX_TOTAL_BYTES = 8 * 1024 * 1024')&&x.producer.includes('CHUNK_BYTES = 3072'));
const protocol='p196-profile-existing-pool-key-bridge-repair1-checkout-owned-original-stage-stdout-v1';ok('protocol exact',s.includes("v.schema==='"+protocol+"'")&&x.producer.includes("'schema': '"+protocol+"'"));
ok('scoped function',s.includes('function decodeExistingPoolCongruenceRepair1CheckoutOwnedDiagnostics(log)'));
ok('hosted source binding',c.hosted_source_commit===e.hosted_source_commit&&m.hosted_source_commit===e.hosted_source_commit&&c.plan_sha256===e.hosted_plan_sha256&&c.source_manifest_sha256===e.hosted_source_manifest_sha256);
for(const[k,v]of Object.entries(c))if(k.startsWith('actual_')&&k!=='actual_binding_and_independent_review_required_before_decode')ok('unbound '+k,v===null);
ok('source-only permissions',q.execution_authorized===false&&e.source_only===true&&q.original_intake_owner==='Root');
for(const k of ['decoder_calls','fixture_calls','original_log_reads','artifact_reads','proof_calls'])ok('zero subject '+k,e[k]===0&&m[k]===0);
const rows=new Map(x.treeRows.map(z=>[z.path,z]));ok('16 immutable tree identities',rows.size===16&&!x.truncated);
for(const z of m.files){const a=rows.get(z.path);ok('tree/manifest '+z.path,!!a&&a.sha===z.git_blob&&a.size===z.bytes);}
ok('manifest current identity',rows.get('source_manifest.json').sha==='73e4dba6da536dc130bf38873c595633e3ca0fe2'&&rows.get('source_manifest.json').size===4512&&H(x.manifestRaw)==='b47cc7e43bf4ad94a1feb8f7f2e0d6918ab5b25a4e412cc7840b88e475591b06');
return{status:'PASS_INDEPENDENT_DECODER_SOURCE_METADATA_ONLY',checks:checks.length,all_pass:true,results:checks,unchanged_helper_pins:pins,operations:9,substitutions:13,subject_calls:0,decoder_calls:0,fixture_calls:0,original_reads:0,artifact_reads:0,proof_calls:0};
}
