"use strict";
function recover(previousCompleteText,currentReceiptsText){
 const state=JSON.parse(previousCompleteText);state.version=156;state.latest_v156=JSON.parse(currentReceiptsText);
 return JSON.stringify(state,null,2)+"\n";
}
