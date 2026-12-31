return function makeEnglishPair(H,original,currentPath){
 const source=original.complete_utf8,spans=[];let cursor=0,out="";
 for(let i=0;i<source.length;i++)if(source[i]==="和"||source[i]==="有"){
  const word=source[i]==="和"?"and":"has";
  const left=i>0&&/[A-Za-z0-9]/.test(source[i-1])?" ":"",right=i+1<source.length&&/[A-Za-z0-9]/.test(source[i+1])?" ":"";
  const after=left+word+right;out+=source.slice(cursor,i)+after;spans.push({start:i,end:i+1,before:source[i],after,line:source.slice(0,i).split("\n").length});cursor=i+1;
 }
 out+=source.slice(cursor);if(/[\u3400-\u9fff]/.test(out))throw Error("UNTRANSLATED_TEXT");
 let inverse=out;for(let i=spans.length-1;i>=0;i--){const s=spans[i],delta=spans.slice(0,i).reduce((n,r)=>n+r.after.length-r.before.length,0),at=s.start+delta;if(inverse.slice(at,at+s.after.length)!==s.after)throw Error("ENGLISH_INVERSE_SPAN");inverse=inverse.slice(0,at)+s.before+inverse.slice(at+s.after.length);}
 if(inverse!==source)throw Error("ENGLISH_WHOLE_INVERSE");
 const lines=s=>{const a=s.split(/\r\n|\n|\r/);if(a[a.length-1]==="")a.pop();return a;};
 const banner="> **English reading copy.** Original "+currentPath+"; Git "+original.identity.git_blob+". Historical claims and pending verification remain at their exact original scope.\n\n";
 const english=banner+out,path=currentPath.replace(/\.md$/i,".en.md");
 if(lines(out).length!==lines(source).length)throw Error("LINE_COUNT");
 return{source_path:currentPath,english_path:path,source:original.identity,english:H.pin(english),whole_before:source,whole_after:english,banner,translation_spans:spans,body_line_count:lines(source).length,display_to_source_line_map:lines(source).map((_,i)=>i+1),whole_byte_inverse:true,qualification:"Only the listed Chinese prose words become English; all other source bytes, statements, commands, identity pins, status assertions, ordering and line boundaries remain literal. The one-line banner is stripped by the unchanged public readable_source_fields contract. This is not a fresh verification report."};
};
