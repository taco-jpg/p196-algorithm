function build(I){
const H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),pin=s=>({git_blob:H.gitBlob(H.utf8(s)),bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s))}),O=JSON.parse(JSON.stringify(I.original_outputs));
const old=O.older_source.raw;if(old.split(I.needle).length!==2)throw Error("nonunique insertion");const raw=old.replace(I.needle,I.insertion+I.needle);O.older_source={raw,pin:pin(raw)};
const m=JSON.parse(O.older_metadata.raw);m.source=pin(raw);const mr=JSON.stringify(m,null,2)+"\n";O.older_metadata={raw:mr,pin:pin(mr)};return O;
}