// Pure DATA reproduction. Lean sources are read as inert text.
const fs=require('fs'),path=require('path'),crypto=require('crypto'),vm=require('vm');
const base=path.resolve(__dirname,'../audit-alias-source-review'),C=path.join(base,'candidate'),R=path.join(base,'review');
const J=p=>JSON.parse(fs.readFileSync(p,'utf8')),T=p=>fs.readFileSync(p,'utf8');
const sha=b=>crypto.createHash('sha256').update(b).digest('hex');
const git=b=>crypto.createHash('sha1').update(Buffer.from('blob '+b.length+'\0')).update(b).digest('hex');
const canon=v=>Array.isArray(v)?'['+v.map(canon).join(',')+']':v&&typeof v==='object'?'{'+Object.keys(v).sort().map(k=>JSON.stringify(k)+':'+canon(v[k])).join(',')+'}':JSON.stringify(v);
const bindings=J(path.join(R,'INDEPENDENT_BINDINGS.json')),recipe=J(path.join(R,'INDEPENDENT_DATA_INPUTS.json')),original=J(path.join(R,'INDEPENDENT_GIT_INPUTS.json')),actual=J(path.join(__dirname,'ACTUAL_GIT_INPUTS.json'));
if(actual.candidate_packet.truncated||actual.candidate_packet.sha!==recipe.exact_candidate_input.packet)throw Error('Actual packet identity mismatch');
const rawRows=Object.fromEntries(actual.candidate_packet.tree.filter(x=>x.type==='blob').map(x=>[x.path,x]));
const files={},checks=[];
for(const row of bindings.rows){const b=fs.readFileSync(path.join(C,row.path)),raw=rawRows[row.path];if(!raw||b.length!==row.bytes||sha(b)!==row.sha256||git(b)!==row.git_blob_sha1||raw.sha!==row.git_blob_sha1||raw.size!==row.bytes||raw.mode!==row.mode)throw Error('Current90 exact body mismatch '+row.path);files[row.path]=b.toString('utf8');checks.push({path:row.path,bytes:b.length,sha256:sha(b),git_blob_sha1:git(b),actual_mode:raw.mode,whole_local_body_read:true});}
if(checks.length!==90||Object.keys(rawRows).length!==90)throw Error('Current90 coverage');
if(canon(actual.candidate_commit)!==canon(original.actual_commit)||canon(actual.candidate_packet)!==canon(original.actual_tree))throw Error('Fresh actual candidate Git inputs differ');
if(actual.review_commit.sha!=='9664b94219ee40203ccd9a9ac2c4fb4388b9f8d2'||actual.review_commit.parents.length!==1||actual.review_commit.parents[0].sha!==recipe.exact_candidate_input.commit)throw Error('Review ancestry differs');
const reviewRows=J(path.join(__dirname,'WHOLE_REVIEW_READBACKS.json')).full_readbacks;
if(reviewRows.length!==22||actual.review_delta.files.length!==22||actual.review_delta.files.some(x=>x.status!=='added'))throw Error('Review exact22 coverage');
for(const row of reviewRows){const b=fs.readFileSync(path.join(R,row.path));if(b.length!==row.bytes||sha(b)!==row.sha256||git(b)!==row.git_blob_sha1)throw Error('Authenticated review body changed '+row.path);}
const ih=T(path.join(R,recipe.helper)),ic=T(path.join(R,recipe.checker)),ah=files['HASH_HELPERS.js'],ac=files['AUTHOR_DATA_CHECKER.js'];
for(const [name,body] of [['independent helper',ih],['independent checker',ic],['author helper',ah],['author checker',ac]])if(/\b(?:require|eval|Function)\s*\(|\bprocess\s*\.|\b(?:fetch|import)\s*\(/.test(body))throw Error('Non-DATA operation in '+name);
const AH=vm.runInNewContext(ah+'\n;({pins,canon});',{}, {timeout:10000});
const author=vm.runInNewContext(ac+'\nverifyAliasRepair(files,JSON.parse(files["ACCEPTED_SOURCE_REUSE.json"]).rows,H);',{files,H:AH},{timeout:30000});
const expectedAuthor=J(path.join(R,'REPRODUCED_AUTHOR_DATA_CHECKS.json'));
if(author.check_count!==533||author.failed!==0||canon(author)!==canon(expectedAuthor)||canon(author)!==canon(JSON.parse(files['AUTHOR_DATA_CHECKS.json'])))throw Error('Exact author533 reproduction failed');
const H=vm.runInNewContext(ih+'\n;({utf8,sha1bytes,sha256bytes,fingerprint,hashEntries,buildGitTree,canon});',{}, {timeout:10000});
const I={files,candidate:recipe.exact_candidate_input,actual_commit:original.actual_commit,early_commit:original.early_commit,actual_tree:original.actual_tree,compare_current:original.compare_current,compare_early:original.compare_early,prior_main_authority:original.prior_main_authority,failure_authority:original.failure_authority,coverage:bindings.whole_body_coverage,prior_reviews:J(path.join(R,'INDEPENDENT_PRIOR_REVIEW_BODIES.json')).bodies,author_readback:J(path.join(R,'evidence/AUTHOR_SOURCE_READBACK.json')),author_report:author};
const reproduced=vm.runInNewContext(ic+'\nverifyAliasSourceReview(I,H);',{I,H},{timeout:30000});
const expected=J(path.join(R,'INDEPENDENT_DATA_CHECKS.json'));
fs.writeFileSync(path.join(__dirname,'REPRODUCED_INDEPENDENT_DATA_CHECKS.json'),JSON.stringify(reproduced,null,2)+'\n');
const report={schema:1,status:reproduced.check_count===3126&&reproduced.failed===0&&canon(reproduced)===canon(expected)?'PASS_ROOT_GENUINE_SOURCE_REVIEW_AUTHENTICATION':'FAIL_ROOT_GENUINE_SOURCE_REVIEW_AUTHENTICATION',candidate:recipe.exact_candidate_input,review_commit:actual.review_commit.sha,whole_current90_bindings:checks,whole_fresh_review_reads:22,independent_records:reproduced.check_count,independent_failed:reproduced.failed,independent_whole_report_exact:canon(reproduced)===canon(expected),author_records:533,author_whole_report_exact:true,original_17_14_five:true,current_source_changes:2,source_scope:'Four current original full endpoints remain uncompiled; source review is not control approval or native acceptance.',execution:{lean:0,native:0,models:0,project_helpers:0,controllers:0,original_provider_requests:0,refs:0}};
fs.writeFileSync(path.join(__dirname,'ROOT_SOURCE_AUTHENTICATION.json'),JSON.stringify(report,null,2)+'\n');
console.log(JSON.stringify({status:report.status,independent_records:report.independent_records,independent_failed:report.independent_failed,independent_whole_report_exact:report.independent_whole_report_exact,author_records:533,whole_current_bodies:90,fresh_review_bodies:22}));
if(report.status.startsWith('FAIL'))process.exitCode=1;
