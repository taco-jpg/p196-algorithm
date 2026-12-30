return function(H,B,manifestRaw,chunkBodies,readerRaw,inventory){
const need=(v,c)=>{if(!v)throw Error(c);},eq=(a,b)=>a&&b&&a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
const UTF=new Function(B["utf8.js"])(),base64=new Function(B["base64.js"])();
const r=new Function(B["reassemble.js"])()(H,base64,manifestRaw,chunkBodies),z=r.zip_bytes;
const u16=p=>{need(p>=0&&p+2<=z.length,"NAME_U16");return z[p]+256*z[p+1];},u32=p=>{need(p>=0&&p+4<=z.length,"NAME_U32");return (z[p]+256*z[p+1]+65536*z[p+2]+16777216*z[p+3])>>>0;};
let e=-1;for(let p=z.length-22;p>=Math.max(0,z.length-65557);p--)if(u32(p)===0x06054b50&&p+22+u16(p+20)===z.length){e=p;break;}
need(e>=0&&u16(e+10)===279,"EXACT_CENTRAL_COUNT");
let p=u32(e+16);const names=[];
for(let i=0;i<279;i++){need(u32(p)===0x02014b50&&p+46<=e,"NAME_CENTRAL");const n=u16(p+28),x=u16(p+30),c=u16(p+32);need(p+46+n+x+c<=e,"NAME_BOUND");names.push(UTF(z.slice(p+46,p+46+n)));p+=46+n+x+c;}
need(p===e,"NAME_COMPLETE");
const prefix="p196-hosted-outercatalog-output/",expected=inventory.files.map(x=>prefix+x.path).concat([prefix+"OUTPUT-INVENTORY.json","p196-hosted-outercatalog-bundle/bootstrap.json"]);
need(inventory.files.length===277&&new Set(names).size===279&&new Set(expected).size===279&&names.every(x=>expected.includes(x)),"CURRENT_INVENTORY_MEMBER_SET");
const wanted=expected.filter(path=>path===prefix+"RESULT.json"||path===prefix+"OUTPUT-INVENTORY.json"||path===prefix+"owned-tests/hosted-owned-tests.stderr"||path===prefix+"owned-tests/report.json"||path.startsWith(prefix+"audit/")&&(path.endsWith(".json")||path.endsWith(".stdout")||path.endsWith(".stderr"))||path.startsWith(prefix+"stages/")&&path.endsWith(".result.json")||path==="p196-hosted-outercatalog-bundle/bootstrap.json");
const v=new Function(readerRaw)()(H,UTF,z,r.archive_identity,names,wanted);
const byPath=Object.fromEntries(v.files.map(x=>[x.path,x]));
for(const f of inventory.files)need(eq(byPath[prefix+f.path]?.identity,f.identity),"CURRENT_MEMBER_WHOLE_IDENTITY:"+f.path);
need(inventory.files.reduce((s,x)=>s+x.identity.bytes,0)===inventory.total_bytes,"INVENTORY_TOTAL");
const rawInventory=byPath[prefix+"OUTPUT-INVENTORY.json"].complete_utf8,parsedInventory=JSON.parse(rawInventory);
need(JSON.stringify(parsedInventory)===JSON.stringify(inventory),"ARCHIVE_LOG_INVENTORY_EQUAL");
delete r.zip_bytes;
return {schema:"p196.successful-Guard2-whole-archive-validation.v1",reassembly:r,member_validation:v,inventory_exact_matches:277,inventory_bytes:inventory.total_bytes,original_owned_tests:JSON.parse(byPath[prefix+"owned-tests/report.json"].complete_utf8),archive_members_executed:false,native_verification_credit:null};
};