"use strict";
function recover(previousCompleteText,currentReceiptsText){
  const state=JSON.parse(previousCompleteText);
  state.version=155;
  state.latest_v155=JSON.parse(currentReceiptsText);
  return JSON.stringify(state,null,2)+"\n";
}
