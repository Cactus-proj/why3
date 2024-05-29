.text 

.global main

f:      movl    $0, %eax
        jmp     .L2
.L3:    addq    %rdi, %rax
        leaq    -1(%rdi), %rdi
.L2:    testq   %rdi, %rdi
        jg      .L3
        ret

main:   pushq   %rbx
        call f
        xorq    %rax, %rax
        popq    %rbx
        ret
        