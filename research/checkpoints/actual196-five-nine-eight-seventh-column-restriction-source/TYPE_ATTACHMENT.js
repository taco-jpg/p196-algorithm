function renderScheduledAttachmentType(a){
 switch(a[0]){
 case "id": case "num": return a[1];
 case "app": return "("+renderScheduledAttachmentType(a[1])+" "+renderScheduledAttachmentType(a[2])+")";
 case "op": return "("+renderScheduledAttachmentType(a[2])+" "+a[1]+" "+renderScheduledAttachmentType(a[3])+")";
 case "bind": return "("+a[1]+" "+a[2]+(a[3]===null?"":" : "+renderScheduledAttachmentType(a[3]))+", "+renderScheduledAttachmentType(a[4])+")";
 default: throw Error("unsupported raw AST "+a[0]);
 }
}
function appendScheduledAttachmentConjunction(a,tail){
 return a[0]==="op"&&a[1]==="∧"?
  ["op","∧",a[2],appendScheduledAttachmentConjunction(a[3],tail)]:
  ["op","∧",a,tail];
}