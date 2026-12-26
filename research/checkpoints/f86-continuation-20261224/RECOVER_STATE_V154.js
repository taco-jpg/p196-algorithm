function recover(previousCompleteText, currentReceiptsText) {
  const state = JSON.parse(previousCompleteText);
  state.current_checkpoint_version = 154;
  state.latest_v154 = JSON.parse(currentReceiptsText);
  return JSON.stringify(state, null, 2) + "\n";
}
