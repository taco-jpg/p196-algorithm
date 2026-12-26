function reviewConstructorDecoder(x,H,C){
const checks=[],fail=[],eq=(a,b)=>JSON.stringify(C(a))===JSON.stringify(C(b)),need=(v,l)=>{checks.push({label:l,pass:!!v});if(!v)fail.push(l);},size=s=>unescape(encodeURIComponent(s)).length;
const c=x.contract,q=x.request,d=x.derivation,source=x.source,parent=x.parent,producer=x.producer,p=x.plan,sc=x.stdout;
need(H(source)===c.decoder_sha256&&size(source)===11951,'current decoder raw identity');need(H(parent)===d.parent_decoder.sha256&&size(parent)===11424,'accepted parent decoder identity');
need(H(producer)===c.producer_sha256&&size(producer)===6576,'actual constructor producer');need(H(x.contractRaw)===q.required_review_fields.contract_sha256,'contract raw identity');
let s=parent,total=0;for(const o of d.operations){const n=s.split(o.before).length-1;need(n===o.replacements,'forward '+o.label);s=s.split(o.before).join(o.after);total+=n;}need(s===source&&d.operations.length===12&&total===14,'12 exact edits14 substitutions');
for(const o of d.operations.slice().reverse()){need(s.split(o.after).length-1===o.replacements,'inverse '+o.label);s=s.split(o.after).join(o.before);}need(s===parent,'exact inverse to accepted parser');
function span(s,name){const re=new RegExp('^[ \\t]*function '+name+'\\(','m'),m=re.exec(s);if(!m)return null;const start=m.index,b=s.indexOf('{',start);let depth=0;for(let i=b;i<s.length;i++){if(s[i]==='{')depth++;if(s[i]==='}'&&--depth===0)return s.slice(start,i+1)+'\n';}return null;}
for(const r of c.unchanged_helpers){const a=span(parent,r.name),b=span(source,r.name);need(a!==null&&a===b&&H(b)===r.sha256&&size(b)===r.bytes,'unchanged helper '+r.name);}need(c.unchanged_helpers.length===5,'five unchanged byte/frame helpers');
const js=source.slice(source.indexOf('  const selections=['),source.indexOf('  const absentStatuses=')),py=producer.slice(producer.indexOf('    selections = ['),producer.indexOf("    emit({'kind': 'OWNED_DIAGNOSTIC_BEGIN'"));
const jrows=Array.from(js.matchAll(/\['([^']+)',([A-Z]+)\+'([^']+)'\]/g)).map(m=>({role:m[1],path:c.origins[m[2]]+m[3]}));
const prows=Array.from(py.matchAll(/\('([^']+)',\s*([A-Za-z]+)\s*\/\s*'([^']+)',\s*([A-Za-z]+)\)/g)).map(m=>({role:m[1],path:c.origins[m[2]]+'/'+m[3],root:c.origins[m[4]]}));
need(jrows.length===23&&prows.length===23&&c.fixed_roles.length===23,'exact23 parsed roles');
for(let i=0;i<23;i++){need(eq(jrows[i],{role:c.fixed_roles[i].role,path:c.fixed_roles[i].path}),'decoder role '+i);need(c.fixed_roles[i].owned_root===prows[i].root&&c.fixed_roles[i].maximum_bytes===4194304&&c.fixed_roles[i].producer_expression===sc.ordered_roles[i].path_expression,'exact role root/cap/expression '+i);need(prows[i].role===jrows[i].role&&prows[i].path===jrows[i].path,'producer role '+i);need(prows[i].path.startsWith(prows[i].root+'/'),'owned producer root '+i);need(sc.ordered_roles[i].role===jrows[i].role,'stdout contract ordered role '+i);}
const cap=source.indexOf('  const MAX_ORIGINAL_LOG_UTF8_BYTES=67108864;'),split=source.indexOf("log.split('\\n')"),json=source.indexOf('JSON.parse(line');
need(cap>0&&cap<split&&cap<json&&source.includes("code>=0xD800&&code<=0xDFFF")&&source.includes('originalLogUtf8Bytes+=code<=0x7F?1:code<=0x7FF?2:code<=0xFFFF?3:4;')&&source.includes('originalLogUtf8Bytes>MAX_ORIGINAL_LOG_UTF8_BYTES'),'whole well-formedUTF8 cap before split and JSON');
need(c.maximum_original_log_utf8_bytes===67108864&&c.maximum_original_log_utf16_code_units===67108864&&c.full_input_byte_cap_checked_before_split_and_JSON===true&&c.unpaired_utf16_surrogates_refused===true,'contract exact whole-input bounds');
for(const [key,val]of [['maximum_file_bytes',4194304],['maximum_total_bytes',16777216],['chunk_bytes',3072]])need(c[key]===val&&sc[key]===val&&q.required_review_fields[key]===val,'all producer/parser limits '+key);

need(c.protocol===sc.input_schema&&producer.includes(c.protocol)&&source.includes(c.protocol),'exact protocol');
need(c.hosted_source_commit==='054302d6963df6877ca71094beb49adef984f108'&&c.plan_sha256===H(x.planRaw)&&c.source_manifest_sha256===H(x.hostedManifestRaw),'exact independently reviewed hosted source');
need(c.producer_sha256===p.stdout_diagnostic.sha256&&p.stdout_diagnostic.fixed_paths===23,'actual hosted producer binding');
for(const k of Object.keys(c).filter(k=>k.startsWith('actual_')&&k!=='actual_binding_and_independent_review_required_before_decode'))need(c[k]===null,'future actual slot null '+k);
need(c.actual_binding_and_independent_review_required_before_decode===true&&c.original_intake_owner==='Root'&&c.new_original_binding_pending===true,'Root-only future actual binding');
for(const k of ['decoder_invocations','fixture_calls','original_log_reads','artifact_downloads','archive_scans','compiler_calls','proof_calls','subject_calls'])need(c[k]===0,'source-only counter '+k);
need(!x.tree.truncated,'complete bounded decoder tree');
for(const r of x.manifest.files){const z=x.tree.tree.find(z=>z.path===r.path);need(z&&z.type==='blob'&&z.mode==='100644'&&z.sha===r.git_blob&&z.size===r.bytes,'decoder source identity '+r.path);}
need(x.tree.tree.filter(r=>r.type==='blob').length===17,'exact17 decoder source files');
const required={...q.required_review_fields,reviewed_commit:x.subject};need(required.decoder_sha256===H(source)&&required.contract_sha256===H(x.contractRaw)&&required.producer_sha256===H(producer),'final required hashes');need(required.status==='PASS_NATIVE_SEED196_CONSTRUCTOR_OWNED_FIRST_COMPILE_STDOUT_DECODER_SOURCE','exact review status');
return{schema:'p196-root-seed196-constructor-decoder-source-validation-v1',status:fail.length?'FAIL':'PASS',checks:checks.length,failures:fail,check_records:checks,review_fields:required,decoder_calls:0,fixture_calls:0,compiler_calls:0,proof_calls:0,original_intake_calls:0};
}
