import { readFileSync, lstatSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
const args=process.argv.slice(2);
if(args.length!==2)throw new Error("Usage: node decode-path-versions.mjs INPUT_JSON NEW_OUTPUT_JSON");
const st=lstatSync(args[0]);
if(!st.isFile()||st.isSymbolicLink()||st.size>100663296)throw new Error("Input must be one regular JSON file within 96 MiB");
const raw=readFileSync(args[0]),text=raw.toString("utf8");
if(!Buffer.from(text,"utf8").equals(raw))throw new Error("Input is not exact UTF-8");
const H={pin(s){const b=Buffer.from(s,"utf8");return{bytes:b.length,sha256:createHash("sha256").update(b).digest("hex"),git_blob:createHash("sha1").update(Buffer.from("blob "+b.length+"\0","utf8")).update(b).digest("hex")};}};
const codec=(function(){
return function(H,input,mode){
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const CC=["content_index","tuple","current_path","logical_subject_path","subject","package","purpose","disposition","selected_original_path","original_paths","version_indexes","original_status_credit_transferred"];
const VC=["index","original_path","content_index","original_tuple","current_path","occurrences"],OC=["stage","commit","side","kind"];
function expand(M){
 if(M.schema!=="p196.fixed73.lossless-version-matrix.v1"||!same(M.content_columns,CC)||!same(M.version_columns,VC)||!same(M.occurrence_columns,OC))throw Error("MATRIX_SCHEMA");
 const path=i=>{if(!Number.isSafeInteger(i)||typeof M.paths[i]!=="string")throw Error("PATH_INDEX");return M.paths[i];},commit=i=>{if(!Number.isSafeInteger(i)||typeof M.commits[i]!=="string")throw Error("COMMIT_INDEX");return M.commits[i];};
 const contents=M.contents.map(a=>{if(a.length!==CC.length)throw Error("CONTENT_WIDTH");const r={};for(let i=0;i<CC.length;i++)r[CC[i]]=a[i];for(const k of ["current_path","logical_subject_path","package","selected_original_path"])r[k]=path(r[k]);r.original_paths=r.original_paths.map(path);return r;});
 const versions=M.versions.map(a=>{if(a.length!==5)throw Error("VERSION_WIDTH");const c=contents[a[2]];if(!c||c.content_index!==a[2])throw Error("CONTENT_INDEX");return{index:a[0],original_path:path(a[1]),content_index:a[2],original_tuple:c.tuple,current_path:path(a[3]),occurrences:a[4].map(x=>{if(x.length!==4)throw Error("OCCURRENCE_WIDTH");return{stage:x[0],commit:commit(x[1]),side:x[2],kind:x[3]};})};});
 const out={};for(const k of M.expanded_field_order)out[k]=k==="content_rows"?contents:k==="versions"?versions:M.header[k];
 const raw=JSON.stringify(out)+"\n";if(!same(H.pin(raw),M.expanded_identity))throw Error("EXPANDED_WHOLE_IDENTITY");return out;
}
if(mode==="decode")return expand(input);
const paths=[],pathMap=new Map(),commits=[],commitMap=new Map();const pi=s=>{if(!pathMap.has(s)){pathMap.set(s,paths.length);paths.push(s);}return pathMap.get(s);},ci=s=>{if(!commitMap.has(s)){commitMap.set(s,commits.length);commits.push(s);}return commitMap.get(s);};
const header={};for(const [k,v] of Object.entries(input))if(k!=="content_rows"&&k!=="versions")header[k]=v;
const contents=input.content_rows.map(r=>{if(!same(Object.keys(r),CC))throw Error("CONTENT_KEYS");return CC.map(k=>["current_path","logical_subject_path","package","selected_original_path"].includes(k)?pi(r[k]):k==="original_paths"?r[k].map(pi):r[k]);});
const versions=input.versions.map(r=>{if(!same(Object.keys(r),VC)||!same(r.original_tuple,input.content_rows[r.content_index].tuple))throw Error("VERSION_KEYS_OR_TUPLE");return[r.index,pi(r.original_path),r.content_index,pi(r.current_path),r.occurrences.map(o=>{if(!same(Object.keys(o),OC))throw Error("OCCURRENCE_KEYS");return[o.stage,ci(o.commit),o.side,o.kind];})];});
const M={schema:"p196.fixed73.lossless-version-matrix.v1",expanded_identity:H.pin(JSON.stringify(input)+"\n"),expanded_field_order:Object.keys(input),header,content_columns:CC,version_columns:VC,occurrence_columns:OC,paths,commits,contents,versions,qualification:"Lossless structural storage only. The complete expanded old-path/version map is recovered byte-for-byte by the included decoder; no validator or preservation obligation is omitted."};
if(!same(expand(M),input))throw Error("FULL_INVERSE");return M;
};
})();
const result=codec(H,JSON.parse(text),"decode"),output=Buffer.from(JSON.stringify(result)+"\n","utf8");
if(output.length>100663296)throw new Error("Expanded correspondence exceeds 96 MiB");
writeFileSync(args[1],output,{flag:"wx",mode:0o600});
process.stdout.write(JSON.stringify({status:"PASS_COMPLETE_EXPANSION",input_bytes:raw.length,output_identity:H.pin(output.toString("utf8")),contents:result.content_rows.length,versions:result.versions.length,source_execution:false})+"\n");
