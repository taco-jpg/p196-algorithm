function applyDirectedEquality(before) {
 const oldLine="  subst u\\n".replace("\\n","\n"),newLine="  rcases hu2 with rfl\\n".replace("\\n","\n");
 if(before.split(oldLine).length!==2)throw Error("Expected one old line");
 const after=before.replace(oldLine,newLine);
 if(after.replace(newLine,oldLine)!==before)throw Error("Inverse mismatch");
 return after;
}
