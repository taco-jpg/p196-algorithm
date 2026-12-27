(function verifyFourSources(){
 const P=eval(load("peer4_ParserSource")),G=eval(load("peer4_GSource")),H=eval(load("peer4_HSource"));
 const eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b)),api=load("peer4_CurrentAPI").value,texts=load("peer4_SourceTexts"),descs=load("peer4_SourceDescriptors"),checks=[],errors=[],apiFindings=[];
 const ck=(name,ok,detail)=>{checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});if(!ok)errors.push(name);};
 let totalHeaders=0,totalPublic=0,totalUnchanged=0,totalRegions=0;const spans={};
 for(const d of descs){
  const role=d.role,old=texts[role].old,current=texts[role].current,auth=api.sources.find(x=>x.role===(role==="prefix"?"prefix_clock":role));
  ck("full historical pin "+role,eq(old.pin,d.old_source));ck("full current pin "+role,eq(current.pin,d.new_source));
  const before=P.declarations(old.text),after=P.declarations(current.text);spans[role]={before,after};
  ck("source declaration count "+role,before.length===after.length&&after.length===auth.declarations.length);
  let f="",cur=0,r=current.text,offset=0;
  for(let j=0;j<d.regions.length;j++){
   const x=d.regions[j];totalRegions++;
   ck("forward original region "+role+":"+j,x.start_utf16>=cur&&old.text.slice(x.start_utf16,x.end_utf16)===x.old_text);
   ck("current shifted region "+role+":"+j,x.new_start_utf16===x.start_utf16+offset&&current.text.slice(x.new_start_utf16,x.new_end_utf16)===x.new_text);
   f+=old.text.slice(cur,x.start_utf16)+x.new_text;cur=x.end_utf16;offset+=x.new_text.length-x.old_text.length;
   ck("reverse current region "+role+":"+j,r.slice(x.start_utf16,x.start_utf16+x.new_text.length)===x.new_text);
   r=r.slice(0,x.start_utf16)+x.old_text+r.slice(x.start_utf16+x.new_text.length);
   ck("region stays inside one declaration "+role+":"+j,before.filter(a=>a.start_utf16<=x.start_utf16&&a.end_utf16>=x.end_utf16).length===1);
  }
  f+=old.text.slice(cur);ck("whole forward inverse "+role,f===current.text);ck("whole reverse inverse "+role,r===old.text);
  const rem=(t,key)=>[...t.matchAll(key)].map(x=>x[0]);
  for(const[topic,re]of[["imports",/^import .+$/gm],["options",/^set_option .+$/gm],["namespaces",/^(?:namespace|end) .+$/gm],["prints",/^#print .+$/gm]])ck("exact "+topic+" "+role,eq(rem(old.text,re),rem(current.text,re)));
  ck("unchanged pre-declaration commands/macros "+role,old.text.slice(0,before[0].start_utf16)===current.text.slice(0,after[0].start_utf16));
  ck("no unsafe new Lean token "+role,!/\b(sorry|admit|axiom|native_decide|implemented_by|unsafe)\b/.test(P.mask(current.text)));
  ck("complete current API source "+role,eq(auth.source,current.pin)&&eq(auth.historical_source,old.pin));
  for(let j=0;j<before.length;j++){
   const a=before[j],b=after[j],given=auth.declarations[j];totalHeaders++;if(!b.private&&b.kind==="theorem")totalPublic++;
   ck("complete header unchanged "+role+":"+a.name,a.name===b.name&&a.kind===b.kind&&a.private===b.private&&a.header===b.header);
   ck("API complete current span "+role+":"+a.name,["name","kind","private","start_utf16","end_utf16","type_end_utf16","header","definition"].every(k=>eq(given[k],b[k])));
   ck("API complete current pins "+role+":"+a.name,eq(given.header_pin,b.header_pin)&&eq(given.definition_pin,b.definition_pin));
   ck("API exact historical body pin "+role+":"+a.name,eq(given.historical_definition_pin,a.definition_pin));
   ck("API proof change flag "+role+":"+a.name,given.definition_changed===(a.definition!==b.definition));
   if(a.definition===b.definition)totalUnchanged++;
   if(!a.private&&a.definition!==b.definition)apiFindings.push({role,name:a.name,public_header_unchanged:true,body_change_regions:d.regions.filter(x=>x.start_utf16>=a.start_utf16&&x.end_utf16<=a.end_utf16).length});
  }
  ck("changed proof inventory "+role,eq(auth.changed_proofs,after.filter((a,i)=>a.definition!==before[i].definition).map(a=>a.name)));
 }
 const prefix=descs.find(x=>x.role==="prefix"),kinds={};for(const x of prefix.regions){
  kinds[x.kind]=(kinds[x.kind]??0)+1;
  if(x.kind==="record"){ck("Prefix record is whitespace-only",x.old_text.replace(/\s+/g,"")===x.new_text.replace(/\s+/g,""));continue;}
  const m=x.old_text.match(/^([ \t]*)have ([A-Za-z0-9_]+) := tr\.(low|high) (\d+) (\d+) \(by decide\) \(by decide\)\n$/);
  ck("numeric exact source call "+x.name,!!m);if(!m)continue;
  const[,indent,alias,kind,us,js]=m,u=Number(us),j=Number(js);
  const rhs=kind==="low"?"L "+u+" "+(j+1)+"=(A "+u+" "+j+"+L "+u+" "+j+")/10":"H "+u+" "+j+"=(A "+u+" "+j+"+H "+u+" "+(j+1)+")/10";
  ck("normalization exact definitional formula "+x.name,x.new_text===x.old_text+indent+"change "+rhs+" at "+alias+"\n");
  ck("normalization parameters exact "+x.name,x.kind===kind&&x.u===u&&x.j===j);
  ck("current-cell interval remains8..11 "+x.name,8<=j&&j<=11);
 }
 ck("Prefix exact normalization inventory",eq(kinds,{record:1,low:89,high:135}));
 ck("all71 source headers",totalHeaders===71);ck("all six public types",totalPublic===6);
 const recordRegion=descs.find(x=>x.role==="early").regions[0];ck("Early record layout only",recordRegion.old_text.replace(/\s+/g,"")===recordRegion.new_text.replace(/\s+/g,""));
 return{checks,errors,spans,apiFindings,totals:{headers:totalHeaders,public_types:totalPublic,unchanged_complete_declarations:totalUnchanged,regions:totalRegions,prefix_kinds:kinds}};
})