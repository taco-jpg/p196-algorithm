return function makeEnglishPair(H,original,currentPath){
 const source=original.complete_utf8,spans=[];let cursor=0,out="";
 if(JSON.stringify(H.pin(source))!==JSON.stringify(original.identity))throw Error("SOURCE_WHOLE_PIN");
 let fenced=false;for(const line of source.split("\n")){if(/^\s*`{3}/.test(line))fenced=!fenced;if(fenced&&/\p{Script=Han}/u.test(line))throw Error("HAN_IN_CODE");for(const m of line.matchAll(/`[^`]*`/g))if(/\p{Script=Han}/u.test(m[0]))throw Error("HAN_IN_INLINE_CODE");}
 const words={"你的":"your","和":"and","有":"has","我":"I","请":"please"};
 for(const m of source.matchAll(/你的|和|有|我|请/g)){
  const i=m.index,word=m[0];let translated=words[word];
  if(word==="有"&&(!source.slice(0,i).endsWith("now ")||!source.slice(i+word.length).startsWith(" complete source")))throw Error("POSSESSION_CONTEXT");
  if(word==="我"&&!/^ (?:am|withdraw|will|reserve|do)\b/.test(source.slice(i+word.length)))throw Error("PRONOUN_CONTEXT");
  if(word==="请"&&(source.slice(0,i).trimEnd()===""||/[.!?]$/.test(source.slice(0,i).trimEnd())||source.slice(source.lastIndexOf("\n",i-1)+1,i).trim()===""))translated="Please";
  const left=i>0&&/[A-Za-z0-9]/.test(source[i-1])?" ":"",right=i+word.length<source.length&&/[A-Za-z0-9]/.test(source[i+word.length])?" ":"";
  const after=left+translated+right;out+=source.slice(cursor,i)+after;spans.push({start:i,end:i+word.length,before:word,after,line:source.slice(0,i).split("\n").length});cursor=i+word.length;
 }
 out+=source.slice(cursor);if(/\p{Script=Han}/u.test(out))throw Error("UNTRANSLATED_TEXT");
 let inverse=out;for(let i=spans.length-1;i>=0;i--){const s=spans[i],delta=spans.slice(0,i).reduce((n,r)=>n+r.after.length-r.before.length,0),at=s.start+delta;if(inverse.slice(at,at+s.after.length)!==s.after)throw Error("ENGLISH_INVERSE_SPAN");inverse=inverse.slice(0,at)+s.before+inverse.slice(at+s.after.length);}
 if(inverse!==source)throw Error("ENGLISH_WHOLE_INVERSE");
 const lines=s=>{const a=s.split(/\r\n|\n|\r/);if(a[a.length-1]==="")a.pop();return a;};
 const banner="> **English reading copy.** Original "+currentPath+"; Git "+original.identity.git_blob+". Historical claims and pending verification remain at their exact original scope.\n\n";
 const english=banner+out,path=currentPath.replace(/\.md$/i,".en.md");
 if(lines(out).length!==lines(source).length)throw Error("LINE_COUNT");
 return{source_path:currentPath,english_path:path,source:original.identity,english:H.pin(english),whole_before:source,whole_after:english,banner,translation_spans:spans,body_line_count:lines(source).length,display_to_source_line_map:lines(source).map((_,i)=>i+1),whole_byte_inverse:true,qualification:"Only the listed Chinese prose words become English; all other source bytes, statements, commands, identity pins, status assertions, ordering and line boundaries remain literal. The one-line banner is followed by exactly one separator; source leading blank lines remain literal and require the selected public readable_source_fields separator handling. This is not a fresh verification report."};
};
