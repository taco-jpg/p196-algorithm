export function recover(previousCompleteText,currentReceiptsText) {
  const state=JSON.parse(previousCompleteText);
  state.current_checkpoint_version=143;
  state.latest_v143=JSON.parse(currentReceiptsText);
  return JSON.stringify(state,null,2)+"\n";
}
