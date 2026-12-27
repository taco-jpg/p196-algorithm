function compareCodeOneAuthor(a,H){
 const checks=[],eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
 function ck(label,pass){checks.push({label,pass:!!pass});}
 ck("author-source-full-pin",eq(a.authorAPI.source,a.source.pin));
 ck("author-nine-own-records",a.authorAPI.own.length===9&&a.own.length===9);
 ck("author-seven-prints",a.authorAPI.prints.length===7);
 ck("author-module",a.authorAPI.module===a.source.module);
 const records=[];
 for(const author of a.authorAPI.own){
  const own=a.own.find(x=>x.name===author.name),at=a.source.text.indexOf(author.full);
  ck("matching-name:"+author.name,!!own&&own.qualified_name===author.qualified_name);
  ck("same-full-declaration:"+author.name,!!own&&own.full===author.full.trimEnd());
  ck("same-type:"+author.name,!!own&&own.type===author.type);
  ck("same-separator:"+author.name,!!own&&own.separator===author.separator);
  ck("same-body:"+author.name,!!own&&own.body===author.body.trimEnd());
  ck("author-reconstruction:"+author.name,author.type+author.separator+author.body===author.full);
  ck("author-source-identity:"+author.name,eq(author.source,a.source.pin));
  ck("author-exact-start:"+author.name,at>=0&&H.utf8(a.source.text.slice(0,at)).length===author.start_byte);
  ck("author-exact-end:"+author.name,at>=0&&H.utf8(a.source.text.slice(0,at+author.full.length)).length===author.end_byte);
  records.push({name:author.name,author,reviewer:own,separator_or_trailing_whitespace_policy:"Both original byte intervals checked; only trailing source separator whitespace omitted by reviewer declBlock."});
 }
 for(const f of a.authorIndex.files){
  const d=a.docs.find(x=>x.pin.git_blob===f.git_blob);
  ck("author-file-pin:"+f.path,!!d&&d.pin.bytes===f.bytes&&d.pin.sha256===f.sha256&&eq(H.pin(d.text),d.pin));
 }
 ck("author-five-original-files",a.authorIndex.files.length===5);
 ck("source-native-pending",a.authorIndex.native==="NOT_INVOKED");
 return{schema:"p196-code1-pending-two-author-api-comparison-v1",status:checks.every(x=>x.pass)?"PASS":"BLOCKED",counts:{checks:checks.length,own:9,author_files:5},checks,records,scope:"Source/API metadata only; no finite or transition evaluation."};
}