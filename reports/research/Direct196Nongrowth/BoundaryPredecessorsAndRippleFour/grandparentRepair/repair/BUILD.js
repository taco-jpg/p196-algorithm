function build(I) {
 const count=I.failedSource.raw.split(I.anchor).length-1;
 if(count!==1)throw Error("insertion anchor is not unique");
 const source=I.failedSource.raw.replace(I.anchor,I.insert+I.anchor);
 if(source.replace(I.insert,"")!==I.failedSource.raw)throw Error("source inverse differs");
 return {source,audit:I.unchangedAudit.raw};
}
