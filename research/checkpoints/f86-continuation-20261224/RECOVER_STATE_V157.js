"use strict";
function recover(previousCompleteText,currentReceiptsText){
 const state=JSON.parse(previousCompleteText);state.version=157;state.latest_v157=JSON.parse(currentReceiptsText);
 return JSON.stringify(state,null,2)+"\n";
}
