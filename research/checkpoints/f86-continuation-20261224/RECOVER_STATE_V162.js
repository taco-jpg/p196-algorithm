function recover(previousCompleteText,currentReceiptsText){
 const state=JSON.parse(previousCompleteText);state.version=162;state.current_checkpoint_version=162;state.latest_v162=JSON.parse(currentReceiptsText);return JSON.stringify(state,null,2)+"\n";
}
