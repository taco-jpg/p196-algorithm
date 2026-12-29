function extract217Literal(body, name, endpoint) {
 const marker="theorem "+name,start=body.indexOf(marker);
 if(start<0||body.indexOf(marker,start+marker.length)>=0)throw Error("Literal declaration not unique");
 const end=body.indexOf("\n#check ",start),block=body.slice(start,end);
 const proofMarker=":=\n  "+endpoint+"\n",assignment=block.indexOf(proofMarker);
 if(assignment<0||block.indexOf(proofMarker,assignment+proofMarker.length)>=0)throw Error("Exact literal endpoint assignment not unique");
 return{name,kind:"theorem",private:false,header:block.slice(0,assignment).trimEnd(),body:block.slice(assignment+2).trimEnd(),block:block.trimEnd()};
}
