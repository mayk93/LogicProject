namespace STLC

-- The types that exists in the language.
inductive SimpleType : Type where
  | Primitive : SimpleType
  | FunctionType : SimpleType → SimpleType → SimpleType
deriving DecidableEq

-- What exists in the language.
inductive Term : Type where
  | Variable : String → SimpleType → Term
  | FunctionDefinition : String → SimpleType → Term → Term
  | FunctionCall : Term → Term → Term

-- Type rules
inductive HasType : Term → SimpleType → Prop where
  -- The annotation is the type. A variable `x: T` has type `T`
  | variableHasItsAnnotatedType
      {name : String} {annotatedType : SimpleType} :
      HasType (.Variable name annotatedType) annotatedType

  -- If the body has return type `returnType`, then the function definiton `(param: paramType) => body` has type `paramType → returnType`
  | functionDefinitionHasFunctionType
      {paramName : String} {paramType returnType : SimpleType} {body : Term} :
      HasType body returnType →
      HasType (.FunctionDefinition paramName paramType body) (.FunctionType paramType returnType)

  -- If a function `fn` has type `paramType → returnType` and the argument has type `paramType`, then `fn(arg)` has type `returnType`
  | functionCallHasReturnType
      {callee argument : Term} {paramType returnType : SimpleType} :
      HasType callee (.FunctionType paramType returnType) →
      HasType argument paramType →
      HasType (.FunctionCall callee argument) returnType

theorem UniquenessOfType
    (term : Term)
    (typeA typeB : SimpleType)
    (proofItHasTypeA : HasType term typeA)
    (proofItHasTypeB : HasType term typeB)
    : typeA = typeB
  := by

  induction proofItHasTypeA generalizing typeB with

  -- The term is a Variable
  | variableHasItsAnnotatedType =>
      cases proofItHasTypeB with
      | variableHasItsAnnotatedType =>
          exact Eq.refl _

  -- The term is a functionDefinition
  | functionDefinitionHasFunctionType bodyHasReturnTypeA uniqueTypeForBody =>
      cases proofItHasTypeB with
      | functionDefinitionHasFunctionType bodyHasReturnTypeB =>
          have returnTypesAreEqual : _ :=
            uniqueTypeForBody (typeB := _) bodyHasReturnTypeB
          cases returnTypesAreEqual
          exact Eq.refl _

  -- The term is a FunctionCall
  | functionCallHasReturnType calleeHasFunctionTypeA argumentHasTypeA uniqueTypeForCallee _ =>
      cases proofItHasTypeB with
      | functionCallHasReturnType calleeHasFunctionTypeB argumentHasTypeB =>
          have FunctionTypesAreEqual : _ :=
            uniqueTypeForCallee (typeB := _) calleeHasFunctionTypeB
          cases FunctionTypesAreEqual
          exact Eq.refl _

end STLC

#check STLC.UniquenessOfType
#check STLC.HasType
#check STLC.SimpleType
