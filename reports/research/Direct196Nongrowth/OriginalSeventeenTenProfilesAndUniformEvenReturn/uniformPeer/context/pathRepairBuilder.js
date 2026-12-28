function build(I){
 const H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")();
 const pin=raw=>{const b=H.utf8(raw);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)};};
 const out={},records=[];
 for(const a of I.selected){
  const spans=[];let at=0;while((at=a.source.raw.indexOf(I.oldPath,at))>=0){spans.push({oldOffset:at,newOffset:at+spans.length*(I.newPath.length-I.oldPath.length),before:I.oldPath,after:I.newPath});at+=I.oldPath.length;}
  if(spans.length!==({guarded:1,upper:1,parity:1,even:4}[a.role]))throw Error("path count "+a.role);
  let raw=a.source.raw;for(const s of [...spans].reverse())raw=raw.slice(0,s.oldOffset)+s.after+raw.slice(s.oldOffset+s.before.length);
  let inverse=raw;for(const s of [...spans].reverse()){if(inverse.slice(s.newOffset,s.newOffset+s.after.length)!==s.after)throw Error("inverse locator");inverse=inverse.slice(0,s.newOffset)+s.before+inverse.slice(s.newOffset+s.after.length);}
  if(inverse!==a.source.raw)throw Error("inverse "+a.role);
  out[a.role+"Source"]={raw,pin:pin(raw)};
  records.push({role:a.role,oldSource:a.source.pin,newSource:pin(raw),auditUnchanged:a.audit.pin,spans,inverseExact:true});
 }
 const ledger={schema:"uniform-guard-profile-path-repair-ledger-v1",status:"SOURCE_ONLY_UNCOMPILED",reason:I.reason,oldPath:I.oldPath,newPath:I.newPath,records,publicTypesUnchanged:true,auditsUnchanged:true,mathematicalClausesUnchanged:true,nativeInvocations:0,oldMathComparisonsReplayed:0};
 const raw=JSON.stringify(ledger,null,2)+"\n";out.ledger={raw,pin:pin(raw)};
 return out;
}