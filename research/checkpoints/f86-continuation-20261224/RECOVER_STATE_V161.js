function recover(previousCompleteText,currentReceiptsText){
  const state=JSON.parse(previousCompleteText);
  state.version=161;
  state.current_checkpoint_version=161;
  state.latest_v161=JSON.parse(currentReceiptsText);
  return JSON.stringify(state,null,2)+"\n";
}
