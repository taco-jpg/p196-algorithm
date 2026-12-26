function declarations(text){
 const marks=[...text.matchAll(/^(private )?(def|theorem)\s+([A-Za-z0-9_]+)/gm)].map(m=>({start:m.index,private:!!m[1],kind:m[2],name:m[3],prefix:m[0]}));
 return marks.map((m,i)=>{const end=i+1<marks.length?marks[i+1].start:text.indexOf("\n#print axioms",m.start),whole=text.slice(m.start,end<0?text.length:end),a=whole.indexOf(":=");return{...m,end,whole,raw_type:whole.slice(m.prefix.length,a),body:whole.slice(a+2)};});
}
function explicitArguments(raw){
 let i=0,arguments=[];
 while(i<raw.length){while(/\s/.test(raw[i]??""))i++;if(raw[i]!== "(")break;let start=i++,depth=1;for(;i<raw.length&&depth;i++){if(raw[i]==="(")depth++;if(raw[i]===")")depth--;}if(depth)throw Error("unbalanced binder");const body=raw.slice(start+1,i-1),colon=body.indexOf(":");if(colon<0)throw Error("untyped binder");arguments.push(...body.slice(0,colon).trim().split(/\s+/));}
 return arguments;
}
function auditExamples(text){
 const marks=[...text.matchAll(/^example\s*$/gm)],out=[];
 for(let i=0;i<marks.length;i++){const start=marks[i].index+marks[i][0].length,a=text.indexOf(":= by",start),end=i+1<marks.length?marks[i+1].index:text.indexOf("\n#print axioms",a);out.push({raw_type:text.slice(start,a),body:text.slice(a+5,end<0?text.length:end)});}
 return out;
}