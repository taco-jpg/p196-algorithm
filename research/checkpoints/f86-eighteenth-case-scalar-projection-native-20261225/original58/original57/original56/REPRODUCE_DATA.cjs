// Pure DATA reproduction: filesystem bytes, hashes, metadata and authored DATA predicates only.
const fs=require('fs'),path=require('path'),crypto=require('crypto');
const [packet,rowsPath,out]=process.argv.slice(2);
if(!packet||!rowsPath||!out)throw Error('Usage: node REPRODUCE_DATA.cjs PACKET CURRENT_GIT_ROWS OUTPUT_REPORT');
const recipe=JSON.parse(fs.readFileSync(path.join(packet,'DATA_INPUT_RECIPE.json'),'utf8'));
const files={};for(const n of recipe.whole_text_paths)files[n]=fs.readFileSync(path.join(packet,n),'utf8');
const rows=JSON.parse(fs.readFileSync(rowsPath,'utf8'));
const helperText=files['DATA_HASH_HELPERS.js'];
const H=eval(helperText+'\n({utf8,sha1bytes,sha256bytes,fingerprint,hashEntries,buildGitTree,canon})');
const verify=eval(files['DATA_CHECKER.js']+'\nverifyThreeFifteenth56Gate');
const admission=JSON.parse(files['accepted_pair/ROOT_NATIVE_ACCEPTANCE.json']);
function crc32(raw){let c=0xffffffff;for(const b of raw){c^=b;for(let j=0;j<8;j++)c=(c>>>1)^((c&1)?0xedb88320:0);}return ((c^0xffffffff)>>>0).toString(16).padStart(8,'0');}
const binary=admission.targets.map(t=>{const n='accepted_custody/'+t.object.path.slice(admission.original_selected_custody.root.length+1),raw=fs.readFileSync(path.join(packet,n));return {path:n,bytes:raw.length,sha256:crypto.createHash('sha256').update(raw).digest('hex'),git_blob_sha1:crypto.createHash('sha1').update(Buffer.from('blob '+raw.length+'\0')).update(raw).digest('hex'),mode:'100644',crc32:crc32(raw),complete_local_read:true};});
const result=verify({files,rows,binary},H);
fs.writeFileSync(out,JSON.stringify(result,null,2)+'\n');
console.log(JSON.stringify({status:result.status,checks:result.check_count,failed:result.failed,whole_text_count:result.whole_text_count,binary_original_reads:result.binary_original_reads}));
process.exitCode=result.failed.length?1:0;
