function reviewExtensionDecoderSource(x,H) {
 const checks=[];const test=(label,v)=>{checks.push({label,pass:!!v});if(!v)throw Error(label);};
 const bytes=s=>unescape(encodeURIComponent(s)).length;
 const canonical=v=>v===null||typeof v!=='object'?JSON.stringify(v):Array.isArray(v)?'['+v.map(canonical).join(',')+']':'{'+Object.keys(v).sort().map(k=>JSON.stringify(k)+':'+canonical(v[k])).join(',')+'}'; const eq=(a,b)=>canonical(a)===canonical(b);
 for(const row of x.manifest.files){const t=x.raw[row.path];test('raw source identity:'+row.path,typeof t==='string'&&H(t)===row.sha256&&bytes(t)===row.bytes);}
 const r=x.request,d=x.derivation,s=x.source,p=x.parent,c=x.contract,pc=x.producerContract;
 test('Published parent source accepted',H(p)===r.parent_decoder.sha256&&x.parentPeer.reviewed_commit===r.parent_decoder_commit&&x.parentPeer.decoder_sha256===H(p));
 test('Published new decoder identity',H(s)===r.decoder.sha256&&bytes(s)===r.decoder.bytes&&r.decoder.git_blob===c.decoder_git_blob);
 test('Hosted producer identity',H(x.producer)===r.producer.sha256&&bytes(x.producer)===r.producer.bytes&&c.producer_git_blob===r.producer.git_blob);
 let f=p; const stages=[];
 for(let j=0;j<d.operations.length;j++){const o=d.operations[j];test('nonempty replacement:'+j,o.before.length>0&&o.after.length>0);test('prior derivative hash:'+j,H(f)===o.previous_sha256);const positions=[];let at=0;while((at=f.indexOf(o.before,at))!==-1){positions.push(at);at+=o.before.length;}test('exact recorded positions:'+j,eq(positions,o.offsets_before)&&positions.length===o.replacements);const prior=f;f=f.split(o.before).join(o.after);test('result derivative hash:'+j,H(f)===o.result_sha256);stages.push({prior,result:f,o});}
 test('five operations twelve substitutions',d.operation_count===5&&d.literal_substitutions===12&&d.operations.length===5&&d.operations.reduce((a,o)=>a+o.replacements,0)===12);
 test('complete forward derivative',f===s);
 for(let j=stages.length-1;j>=0;j--){const {prior,result,o}=stages[j];test('inverse stage input:'+j,f===result);for(let n=o.offsets_before.length-1;n>=0;n--){const at=o.offsets_before[n]+n*(o.after.length-o.before.length);test('inverse exact bounded slice:'+j+':'+n,f.slice(at,at+o.after.length)===o.after);f=f.slice(0,at)+o.before+f.slice(at+o.after.length);}test('inverse stage identity:'+j,f===prior);}
 test('complete inverse equals accepted source',f===p);
 for(const h of d.unchanged_helpers){const marker='function '+h.name+'(';const i=s.indexOf(marker),j=p.indexOf(marker);test('unique helper:'+h.name,i>=0&&s.indexOf(marker,i+1)===-1&&j>=0&&p.indexOf(marker,j+1)===-1);const a=s.lastIndexOf('\n',i)+1,b=p.lastIndexOf('\n',j)+1;const span=s.slice(a,a+h.bytes);test('unchanged exact helper:'+h.name,span===p.slice(b,b+h.bytes)&&H(span)===h.sha256&&bytes(span)===h.bytes);}
 const roots={};for(const m of s.matchAll(/const (ROOT|D|STATE|STAGING|ATTEMPT|PACKAGE)=(?:'([^']*)'|(\w+)\+'([^']*)');/g)){roots[m[1]]=m[2]!==undefined?m[2]:roots[m[3]]+m[4];}
 const producerRoots={...pc.roots,package:'/home/runner/work/p196-algorithm/p196-algorithm/'+pc.roots.package};for(const [key,value]of Object.entries(producerRoots))test('exact static root:'+key,roots[key==='package'?'PACKAGE':key]===value);
 const section=s.slice(s.indexOf('const selections=['),s.indexOf('];',s.indexOf('const selections=['))+2);
 const selections=[...section.matchAll(/\['([^']+)',([A-Z]+)\+'([^']+)'\]/g)].map(m=>({role:m[1],path:roots[m[2]]+m[3]}));
 const producerSection=x.producer.slice(x.producer.indexOf('selections = ['),x.producer.indexOf('\n    ]',x.producer.indexOf('selections = [')));
 const prows=[...producerSection.matchAll(/\('([^']+)', (\w+) \/ '([^']+)', (\w+)\)/g)].map(m=>({role:m[1],root_alias:m[2],relative_path:m[3],allowed_root:m[4]}));
 test('23 distinct roles',selections.length===23&&new Set(selections.map(r=>r.role)).size===23&&prows.length===23&&pc.roles.length===23&&c.fixed_roles.length===23);
 for(let j=0;j<23;j++){test('ordered contract path:'+j,eq(selections[j],c.fixed_roles[j]));test('ordered producer contract:'+j,eq(prows[j],pc.roles[j]));test('ordered producer decoder path:'+j,prows[j].role===selections[j].role&&producerRoots[prows[j].root_alias]+'/'+prows[j].relative_path===selections[j].path);}
 test('bounded new decoder caps',s.includes('4194304')&&s.includes('16777216')&&!s.includes('2097152')&&!s.includes('8388608'));
 test('bounded new producer caps',x.producer.includes('MAX_FILE_BYTES = 4 * 1024 * 1024')&&x.producer.includes('MAX_TOTAL_BYTES = 16 * 1024 * 1024')&&x.producer.includes('CHUNK_BYTES = 3072'));
 for(const [key,value]of Object.entries({maximum_file_bytes:4194304,maximum_total_bytes:16777216,chunk_bytes:3072}))test('contract capacities:'+key,c[key]===value&&pc[key]===value&&r[key]===value);
 test('no inherited target strings',!s.includes('FactoredNumericCorrespondence')&&!s.includes('factored_numeric_correspondence')&&!s.includes('factored-numeric-correspondence'));
 for(const [key,v]of Object.entries(c).filter(([k])=>k.startsWith('actual_')&&k!=='actual_binding_and_independent_review_required_before_decode'))test('actual field remains unbound:'+key,v===null);
 test('actual binding and source peer gate',c.actual_binding_and_independent_review_required_before_decode===true&&c.source_only===true&&c.execution_authorized===false);
 for(const key of ['decoder_invocations','fixture_calls','original_log_reads','artifact_downloads','archive_scans','proof_calls'])test('no source execution:'+key,r[key]===0);
 test('producer matches frozen manifest',x.hostedManifest.files.some(row=>row.git_blob===r.producer.git_blob&&row.sha256===r.producer.sha256&&row.bytes===r.producer.bytes));
 return {status:'PASS_INDEPENDENT_SOURCE_METADATA_ONLY',checks:checks.length,failed:0,check_results:checks,subject_evaluations:0,decoder_invocations:0,fixture_calls:0,original_log_reads:0,artifact_downloads:0,archive_scans:0,proof_calls:0};
}
