function review245PrefreezeSelector(I){
 const H=new Function(I.hash_code)(),U=new Function(I.type_utilities+";return {decls};")();
 const by=(raw,n)=>{const a=U.decls(raw).filter(d=>d.name===n);if(a.length!==1)throw Error("Nonunique named declaration");return a[0];};
 const old=by(I.initial_source,"low100_maximum_rows"),current=by(I.source,"low100_maximum_rows");
 const before="(highT : (t+y)/10=0) (highR : (r+z)/10=0)",after="(_highT : (t+y)/10=0) (_highR : (r+z)/10=0)";
 const patchedHeader=old.header.replace(before,after);
 const patched=I.initial_source.replace(old.header,patchedHeader);
 return [{id:"prefreeze.whole.forward",pass:patched===I.source,evidence:{actual:H.fingerprint(patched),expected:H.fingerprint(I.source),selector:"Exact complete low100_maximum_rows header"}},
 {id:"prefreeze.unique.header.span",pass:old.header.split(before).length-1===1,evidence:{actual:old.header.split(before).length-1,expected:1,selector:"Within the unique low100_maximum_rows declaration header",whole_initial_source_occurrences:I.initial_source.split(before).length-1}}];
}
