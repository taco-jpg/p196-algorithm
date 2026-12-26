"use strict";
function recover(previousCompleteText,currentReceiptsText){
  const state=JSON.parse(previousCompleteText);state.version=158;state.latest_v158=JSON.parse(currentReceiptsText);
  return JSON.stringify(state,null,2)+"\n";
}
