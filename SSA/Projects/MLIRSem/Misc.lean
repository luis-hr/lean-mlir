namespace Misc
def fillIn : List (Option α) → List α → Option (List α)
  | [],            []      => some []
  | .none :: xs,   y :: ys => (y :: ·) <$> fillIn xs ys
  | .some x :: xs, ys      => (x :: ·) <$> fillIn xs ys     -- ys unchanged
  | _,             _       => none
