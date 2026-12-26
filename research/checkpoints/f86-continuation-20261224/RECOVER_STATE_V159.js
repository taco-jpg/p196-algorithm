function recover(previousCompleteText,currentReceiptsText){
  const state=JSON.parse(previousCompleteText);
  state.version=159;
  state.latest_v159=JSON.parse(currentReceiptsText);
  return JSON.stringify(state,null,2)+"\n";
}
