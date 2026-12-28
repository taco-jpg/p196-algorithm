function repair(I){
const J=JSON.parse(JSON.stringify(I)),P=new Function(I.parser+";return{prop};")();
for(const kind of["source","audit"]){
 const old=P.prop(I[kind+"OldPal"]),before=I[kind+"NewPal"],part=old.right.raw;
 if(before.split(part).length!==2)throw Error("non-unique whole parent "+kind);
 J[kind+"NewPal"]=before.replace(part,"("+part+")");
}
J.sourceCorrections=[{kind:"parent-result-grouping",oldSource:"b25310ca84ed0dca1a66d9afda7cddd4348cf221",oldAudit:"6322776674cf6980d8f288092dd4d63a20cdc296",diagnostic:"925eca0730335b772e852574d61ddf6ffb12b44f",change:"Two parenthesis bytes in source and audit each wrap the complete prior result, matching the unchanged proof pair. Original24 domain, all mathematical clauses, helpers and proof body remain literal.",nativeFailure:false}];
return J;
}