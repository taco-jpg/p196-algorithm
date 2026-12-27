return function helpers(load,store,H){
 const C=load("R6:config"),pin=H.pinText,parse=JSON.parse;
 const raw=k=>{const x=load("R6:raw:"+k);if(typeof x!=="string")throw Error("Missing raw "+k);return x;};
 const old=p=>raw("donor/"+p);
 const get=p=>load("R6:new:"+p)??old(p);
 const data=p=>parse(get(p));
 const put=(p,x)=>{const s=typeof x==="string"?x:JSON.stringify(x,null,2)+"\n";store("R6:new:"+p,s);const a=load("R6:newPaths")||[];if(!a.includes(p))a.push(p);store("R6:newPaths",a);return {path:p,...pin(s)};};
 const desc=p=>{const s=load("R6:new:"+p),a=(load("R6:aliases")||{})[p];if(s!==undefined)return {path:p,...pin(s)};if(a)return {path:p,bytes:a.bytes,sha256:a.sha256,git_blob:a.git_blob};return {path:p,...pin(old(p))};};
 const alias=(p,k)=>{const s=raw(k),o=load("R6:origin:"+k),a=load("R6:aliases")||{};if(!o)throw Error("Missing origin "+k);a[p]={path:p,...pin(s),origin_commit:o.commit,origin_path:o.path,role:"EXACT_CURRENT_PUBLISHED_EVIDENCE"};store("R6:aliases",a);return {path:p,...pin(s)};};
 const replace=(s,from,to)=>{const n=s.split(from).length-1;if(n<1)throw Error("Missing replacement "+from);return {text:s.split(from).join(to),count:n};};
 const program=(p,ops)=>{let s=old(p);const edits=[];for(const [from,to]of ops){if(from===to)continue;const z=replace(s,from,to);s=z.text;edits.push({from,to,occurrences:z.count});}put(p,s);const d=load("R6:programDerivations")||[];d.push({path:p,parent:pin(old(p)),current:pin(s),operations:edits});store("R6:programDerivations",d);return s;};
 const history=p=>{const a=load("R6:aliases")||{};const rawText=load("R6:raw:donor/"+p);const row=JSON.parse(raw("donor/source_manifest.json")).files.find(x=>x.path===p);const d=typeof rawText==="string"?pin(rawText):row;if(!d)throw Error("Missing donor identity "+p);a["history/repair5_exact/"+p]={path:"history/repair5_exact/"+p,bytes:d.bytes,sha256:d.sha256,git_blob:d.git_blob,origin_commit:C.donor,origin_path:C.donorPrefix+"/"+p,role:"EXACT_DONOR_HISTORY"};store("R6:aliases",a);};
 const inherited=p=>({origin_commit:C.donor,exact_record:"history/repair5_exact/"+p,unmodified_earlier_failure_and_cumulative_fields_are_historical:true,current_failure_in:"current_previous_failure"});
 return {C,pin,raw,old,get,data,put,desc,alias,replace,program,history,inherited};
};