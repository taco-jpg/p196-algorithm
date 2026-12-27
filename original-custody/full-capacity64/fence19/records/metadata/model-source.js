
return (() => {
 const M=1024**2, legacy={expanded_bytes:32*M,member_bytes:16*M,entries:128,regular_members:null,work_seconds:480,total_seconds:660};
 const full={...legacy,expanded_bytes:64*M}, rows=[];
 const equal=(a,b)=>a&&b&&Object.keys(a).length===Object.keys(b).length&&Object.keys(a).every(k=>Object.hasOwn(b,k)&&a[k]===b[k]);
 function select(limits,kind="native-full",validatedOpaque=true){
   if(limits===null||equal(limits,legacy))return {expanded:32*M,backup:64*M,disk:256*M};
   if(!equal(limits,full))throw Error("CAPACITY_PROFILE_EXACT");
   if(kind!=="native-full"||!validatedOpaque)throw Error("FULL_CAPACITY_REQUIRES_OPAQUE_ORIGINAL");
   return {expanded:64*M,backup:128*M,disk:512*M};
 }
 function test(name,fn,expected){
   let got;try{got=fn();}catch(e){got=e.message;}
   const pass=JSON.stringify(got)===JSON.stringify(expected);rows.push({name,expected,observed:got,passed:pass});if(!pass)throw Error(name);
 }
 test("legacy fixture default",()=>select(null),{expanded:32*M,backup:64*M,disk:256*M});
 test("exact legacy",()=>select(legacy),{expanded:32*M,backup:64*M,disk:256*M});
 test("exact full",()=>select(full),{expanded:64*M,backup:128*M,disk:512*M});
 test("missing opaque",()=>select(full,"native-full",false),"FULL_CAPACITY_REQUIRES_OPAQUE_ORIGINAL");
 for(const kind of["native-delta","maintenance-regressions","documentation-language","source-reference-diagnostics"])test("wrong kind "+kind,()=>select(full,kind),"FULL_CAPACITY_REQUIRES_OPAQUE_ORIGINAL");
 for(const key of Object.keys(full)){
   test("altered "+key,()=>select({...full,[key]:full[key]===null?1:full[key]+1}),"CAPACITY_PROFILE_EXACT");
   const absent={...full};delete absent[key];test("absent "+key,()=>select(absent),"CAPACITY_PROFILE_EXACT");
 }
 test("extra bound",()=>select({...full,unreviewed:1}),"CAPACITY_PROFILE_EXACT");
 for(const expanded of[33*M,48*M,64*M-1,64*M+1,128*M])test("unselected expansion "+expanded,()=>select({...full,expanded_bytes:expanded}),"CAPACITY_PROFILE_EXACT");
 for(const [name,value,cap,pass]of[
 ["archive at boundary",8*M,8*M,true],["archive above",8*M+1,8*M,false],
 ["member at boundary",16*M,16*M,true],["member above",16*M+1,16*M,false],
 ["legacy expansion",32*M,32*M,true],["legacy expansion above",32*M+1,32*M,false],
 ["full expansion",64*M,64*M,true],["full expansion above",64*M+1,64*M,false],
 ["legacy backup",64*M,64*M,true],["legacy backup above",64*M+1,64*M,false],
 ["full backup",128*M,128*M,true],["full backup above",128*M+1,128*M,false],
 ["entries",128,128,true],["entries above",129,128,false]
 ])test(name,()=>value<=cap,pass);
 function opaqueBeforeParse({capability=true,staged=true,whole=true,uploadPending=true,reread=true,receipt=true}={}){
   if(!capability||!staged)return "FULL_CAPACITY_OPAQUE_NOT_STAGED";
   if(!whole||!uploadPending)return "FULL_CAPACITY_OPAQUE_IDENTITY";
   if(!reread)return "FULL_CAPACITY_OPAQUE_REREAD";
   if(!receipt)return "FULL_CAPACITY_OPAQUE_RECEIPT";
   return "PARSING_ALLOWED_AFTER_EXACT_STAGING";
 }
 test("complete opaque staging",()=>opaqueBeforeParse(),"PARSING_ALLOWED_AFTER_EXACT_STAGING");
 for(const [field,expected]of [["capability","FULL_CAPACITY_OPAQUE_NOT_STAGED"],["staged","FULL_CAPACITY_OPAQUE_NOT_STAGED"],["whole","FULL_CAPACITY_OPAQUE_IDENTITY"],["uploadPending","FULL_CAPACITY_OPAQUE_IDENTITY"],["reread","FULL_CAPACITY_OPAQUE_REREAD"],["receipt","FULL_CAPACITY_OPAQUE_RECEIPT"]])test("opaque "+field,()=>opaqueBeforeParse({[field]:false}),expected);
 return {schema:"p196.collector-capacity64.finite-JS-model.v1",status:"MODEL_CHECKS_PASSED",checks:rows,passed:rows.length,failed:0,scope:"Pure-JS capacity-selection/boundary/staging relation model only. Capability validity and whole identities are explicit mocks; real Python methods, cryptographic checks, provider calls, ZIP parsing, file IO and authority are not executed or supplied.",actual_python_tests:null,actual_original_requests:0};
})();
